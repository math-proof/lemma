"""
Load Glaive function-calling data into MySQL, or convert existing rows to RLHF-style records.

**Destination** ``corpus.rlhf``: typical columns include ``id``, ``messages``,
``tools``, ``meta``, ``training`` — match your live schema when inserting.

**Rows written by** ``convert-rlhf`` align with ``corpus.rlhf``:

  ``id`` — Same value as Glaive ``glaiveai:glaive-function-calling-v2``.``id`` (explicit insert).
  ``training`` — Copied from Glaive ``training``.
  ``messages`` — Glaive ``chat`` is split on ``USER:`` / ``ASSISTANT:`` / ``FUNCTION RESPONSE:`` (etc.).
  Assistant segments that contain Glaive-style tool JSON ``{"name", "arguments"}`` become OpenAI-style
  assistant messages with ``tool_calls`` (``id``, ``type``, ``function.name``, ``function.arguments`` as a JSON object, not a string).
  ``FUNCTION`` / ``FUNCTION RESPONSE`` segments become separate ``{"role": "tool", "tool_call_id", "content"}``
  messages in order, matched to the preceding ``tool_calls`` by sequence.
  ``tools`` — Parsed from Glaive ``system``: one JSON array of tools, **or** several adjacent ``{...}``
  tool objects (blank lines between them are fine), normalized toward OpenAI
  ``[{"type": "function", "function": {"name", "description", "parameters"}}]``.

Structured fields (e.g. ``messages`` JSON) are stored in MySQL; ``LOAD DATA`` rejects raw newlines in TSV
cells, so keep large templated strings out of row bulk loads and materialize at training time if needed.

  # ingest from hub (unchanged)
  python models/corpus/load_data.py

  # read corpus.``glaiveai:glaive-function-calling-v2`` -> corpus.rlhf (messages + training + src_id)
  python models/corpus/load_data.py convert-rlhf

Env:
  CONVERT_LIMIT — max source rows (int); unset = all.
  CONVERT_BATCH — rows per MySQL batch (default 2000).
"""
from __future__ import annotations

import ast
import json
import math
import os
import re
import sys
import warnings
from typing import Any, Dict, Iterator, List, Optional, Tuple

from patch import MySQL, json_encode

# ``ast.literal_eval`` compiles *s* as Python; invalid tokens can emit ``SyntaxWarning`` (e.g. ``<unknown>:7``)
# before ``SyntaxError`` — harmless but noisy. Small literals still get a quiet eval.
_MAX_LITERAL_EVAL_CHARS = 2048


def _mysql_json_safe(obj: Any) -> Any:
    """Recursively normalize *obj* so ``json.dumps(..., allow_nan=False)`` is valid for MySQL JSON columns."""
    if obj is None or isinstance(obj, (str, bool, int)):
        return obj
    if isinstance(obj, float):
        return None if math.isnan(obj) or math.isinf(obj) else obj
    if isinstance(obj, dict):
        return {str(k): _mysql_json_safe(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_mysql_json_safe(v) for v in obj]
    if isinstance(obj, bytes):
        return obj.decode('utf-8', errors='replace')
    return str(obj)


def _literal_eval_no_warn(s: str) -> Any:
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', SyntaxWarning)
        return ast.literal_eval(s)


# Line-start roles in Glaive plain-text ``chat`` (see HF dataset viewer). The first capture is for
# ``re.split`` so odd segments are role tags. ``USER``/``ASSISTANT``/``SYSTEM`` are case-insensitive;
# ``FUNCTION``/``TOOL`` are case-sensitive so prose like ``Function:`` (e.g. id 4785) is not a segment.
_ROLE_HEAD = re.compile(
    r'(?m)^\s*((?i:USER|ASSISTANT|SYSTEM)|FUNCTION|TOOL)(?:\s+RESPONSE)?\s*:\s*',
)
_SYSTEM_LABEL = re.compile(r'^\s*SYSTEM\s*:\s*', re.I)
_GLAIVE_CHAT_NOISE = re.compile(r'<\|[^|]+\|>')
_FUNCTIONCALL_TAG = re.compile(r'(?i)<\s*functioncall\s*>')
# Glaive assistant tool blob: "arguments" value may be invalid strict JSON (single quotes, etc.).
_RE_GLAIVE_TOOL_NAME_ARGS = re.compile(
    r'"name"\s*:\s*"([^"\\]*(?:\\.[^"\\]*)*)"\s*,\s*"arguments"\s*:\s*',
    re.DOTALL,
)
# Assistant ``AI to=<function>`` … then either ``code:`` (keyword + colon) **or**
# optional ``>`` then ``:`` (no ``code`` keyword). Function name is a single token.
# Examples: ``AI to=foo {"a":1}``, ``AI to=translate_text>: {...}``, ``AI to=calculate_age code: {...}``.
_RE_AI_TO_TOOL = re.compile(
    r'(?im)(?:^|\n)\s*AI\s+to\s*=\s*([A-Za-z0-9_.-]+)(?:\s+code\s*:\s*|(?:\s*>\s*)?(?::\s*)?\s*)',
)

# Dataset typo ``code>`` instead of ``code`` before ``:`` (e.g. ``calculate_loan_payment code>:``).
_RE_AI_TO_FIX_CODE_GT = re.compile(r'(?im)(AI\s+to\s*=\s*[A-Za-z0-9_.-]+)\s+code\s*>\s*:')


def _normalize_ai_to_typos(s: str) -> str:
    """Fix common ``AI to=`` typos so parsing matches intended Glaive transcripts."""
    return _RE_AI_TO_FIX_CODE_GT.sub(r'\1 code:', s)


def _strip_glaive_chat_noise(s: str) -> str:
    s = _GLAIVE_CHAT_NOISE.sub('', s)
    s = _FUNCTIONCALL_TAG.sub('', s)
    return s.strip()


def _scalar_tool_arguments_to_object(v: Any) -> Optional[Dict[str, Any]]:
    """Wrap a scalar tool argument so ``function.arguments`` is always a ``dict`` (bool before int)."""
    if isinstance(v, bool):
        return {'bool': v}
    if isinstance(v, int):
        return {'int': v}
    if isinstance(v, float):
        return {'float': v}
    return None


def _list_tool_arguments_to_object(arguments: list) -> Dict[str, Any]:
    """Top-level JSON arrays become a single object with a typed key (numbers / strings / objects)."""
    if not arguments:
        return {}
    if all(type(x) in (int, float) for x in arguments):
        return {'numbers': arguments}
    if all(isinstance(x, str) for x in arguments):
        return {'strings': arguments}
    return {'objects': arguments}


def _arguments_to_openai_object(arguments: Any) -> Any:
    """
    Normalize tool ``arguments`` to structured JSON (usually a ``dict``), never a JSON-encoded string.

    Glaive often stores ``"arguments"`` as a string containing JSON (sometimes double-encoded); this
    unwraps those layers so ``tool_calls[].function.arguments`` is a real object for training pipelines.
    """
    if arguments is None:
        return {}
    if isinstance(arguments, dict):
        return arguments
    if isinstance(arguments, list):
        return _list_tool_arguments_to_object(arguments)
    boxed = _scalar_tool_arguments_to_object(arguments)
    if boxed is not None:
        return boxed
    if not isinstance(arguments, str):
        try:
            return _arguments_to_openai_object(json.dumps(arguments, default=str))
        except Exception:
            return {}
    s = arguments.strip()
    if not s:
        return {}
    for _ in range(6):
        try:
            parsed = json.loads(s)
        except json.JSONDecodeError:
            break
        if isinstance(parsed, str):
            s = parsed.strip()
            if not s:
                return {}
            continue
        if isinstance(parsed, dict):
            return parsed
        if isinstance(parsed, list):
            return _list_tool_arguments_to_object(parsed)
        boxed = _scalar_tool_arguments_to_object(parsed)
        if boxed is not None:
            return boxed
        return {}
    if '\n' not in s and len(s) <= _MAX_LITERAL_EVAL_CHARS:
        try:
            parsed = _literal_eval_no_warn(s)
            if isinstance(parsed, dict):
                return parsed
            if isinstance(parsed, list):
                return _list_tool_arguments_to_object(parsed)
            boxed = _scalar_tool_arguments_to_object(parsed)
            if boxed is not None:
                return boxed
        except Exception:
            pass
    return {}


def _loads_relaxed_object(s: str) -> Any:
    """Parse a single JSON object / array; fall back to ``ast.literal_eval`` or substring ``raw_decode``."""
    s = s.strip()
    if not s:
        return None
    try:
        return json.loads(s)
    except json.JSONDecodeError:
        pass
    # Do not compile multi-line blobs as Python (assistant prose); almost never literals.
    if '\n' not in s and len(s) <= _MAX_LITERAL_EVAL_CHARS:
        try:
            return _literal_eval_no_warn(s)
        except Exception:
            pass
    span = _first_json_value(s)
    if span is None:
        return None
    _, _, obj = span
    return obj


def _parse_arguments_value(body: str, i: int) -> Optional[Tuple[Any, int]]:
    """Parse Glaive ``arguments`` value starting at *i*; return ``(arguments_object, end_index)``."""
    n = len(body)
    while i < n and body[i] in ' \t\n\r':
        i += 1
    if i >= n:
        return None
    dec = json.JSONDecoder()
    ch = body[i]
    if ch == '"':
        try:
            val, used = dec.raw_decode(body, i)
            return _arguments_to_openai_object(val), i + used
        except json.JSONDecodeError:
            return None
    if ch == "'":
        j = i + 1
        buf: List[str] = []
        while j < n:
            c = body[j]
            if c == '\\' and j + 1 < n:
                buf.append(body[j + 1])
                j += 2
                continue
            if c == "'":
                inner = ''.join(buf)
                return _arguments_to_openai_object(inner), j + 1
            buf.append(c)
            j += 1
        return None
    if ch == '{':
        try:
            val, used = dec.raw_decode(body, i)
            return _arguments_to_openai_object(val), i + used
        except json.JSONDecodeError:
            return None
    return None


def _extract_glaive_tool_dict_after_name_args(body: str, m: re.Match[str]) -> Optional[dict]:
    """Parse one ``{"name":..., "arguments":...}`` where *m* matches up through ``"arguments":``."""
    ap = _parse_arguments_value(body, m.end())
    if ap is None:
        return None
    arg_obj, _ = ap
    name = m.group(1).replace('\\"', '"')
    return {'name': name, 'arguments': arg_obj}


def _span_outer_tool_dict(body: str, m: re.Match[str]) -> Optional[Tuple[int, int]]:
    """Character span ``[start, end)`` of the enclosing ``{...}`` object around a ``"name"`` match."""
    obj_start = body.rfind('{', 0, m.start() + 1)
    if obj_start < 0:
        return None
    dec = json.JSONDecoder()
    try:
        _, used = dec.raw_decode(body[obj_start:])
        return obj_start, obj_start + used
    except json.JSONDecodeError:
        pass
    depth = 0
    for k in range(obj_start, len(body)):
        if body[k] == '{':
            depth += 1
        elif body[k] == '}':
            depth -= 1
            if depth == 0:
                return obj_start, k + 1
    return None


def _parse_glaive_assistant_tool_objects(body: str) -> List[dict]:
    """Return Glaive-style dicts ``{name, arguments}`` (``arguments`` normalized to JSON objects)."""
    out: List[dict] = []
    pos = 0
    while True:
        m = _RE_GLAIVE_TOOL_NAME_ARGS.search(body, pos)
        if not m:
            break
        one = _extract_glaive_tool_dict_after_name_args(body, m)
        if one:
            out.append(one)
        span = _span_outer_tool_dict(body, m)
        pos = span[1] if span else m.end() + 1
    return out


def _coerce_tool_call_dict(obj: dict) -> Optional[dict]:
    """Glaive / OpenAI assistant tool call: must have ``name`` and either ``arguments`` or ``parameters``."""
    if 'name' not in obj:
        return None
    if 'arguments' not in obj and 'parameters' not in obj:
        return None
    raw = obj.get('arguments', obj.get('parameters', {}))
    return {'name': obj['name'], 'arguments': _arguments_to_openai_object(raw)}


def _parse_ai_to_tool_objects(cleaned: str) -> Tuple[List[dict], List[Tuple[int, int]]]:
    """
    Parse ``AI to=<function>`` … optional ``code`` keyword … ``<json>`` blocks into
    ``[{name, arguments}, ...]`` plus character spans in *cleaned* for assistant ``content``.
    """
    out: List[dict] = []
    spans: List[Tuple[int, int]] = []
    dec = json.JSONDecoder()
    pos = 0
    while pos < len(cleaned):
        m = _RE_AI_TO_TOOL.search(cleaned, pos)
        if not m:
            break
        name = m.group(1).strip()
        j0 = m.end()
        while j0 < len(cleaned) and cleaned[j0] in ' \t':
            j0 += 1
        if j0 >= len(cleaned) or cleaned[j0] not in '{[':
            pos = m.end()
            continue
        try:
            obj, used = dec.raw_decode(cleaned, j0)
        except json.JSONDecodeError:
            pos = m.end()
            continue
        if isinstance(obj, dict):
            if (
                'name' in obj
                and 'arguments' in obj
                and isinstance(obj.get('arguments'), (dict, str))
                and str(obj.get('name')) == str(name)
            ):
                # OpenAI-style envelope pasted after ``AI to=`` — use inner ``arguments`` only.
                arg_obj = obj['arguments']
            else:
                arg_obj = obj
        elif isinstance(obj, list):
            arg_obj = obj
        else:
            pos = m.end()
            continue
        end = j0 + used
        spans.append((m.start(), end))
        out.append({'name': name, 'arguments': _arguments_to_openai_object(arg_obj)})
        pos = end
    return out, spans


def _tool_calls_objects_from_body(body: str) -> List[dict]:
    """
    Collect ``[{name, arguments}, ...]`` from assistant text (strict JSON, relaxed parse, or regex).
    ``arguments`` values are normalized to JSON objects (not double-encoded strings).
    """
    cleaned = _normalize_ai_to_typos(_strip_glaive_chat_noise(body))
    if not cleaned:
        return []

    obj = _loads_relaxed_object(cleaned)
    if obj is not None:
        if isinstance(obj, dict) and 'name' in obj:
            coerced = _coerce_tool_call_dict(obj)
            if coerced:
                return [coerced]
        elif isinstance(obj, list):
            acc = []
            for item in obj:
                if isinstance(item, dict):
                    c = _coerce_tool_call_dict(item)
                    if c:
                        acc.append(c)
            if acc:
                return acc

    rx = _parse_glaive_assistant_tool_objects(cleaned)
    if rx:
        return rx

    ai_objs, _ = _parse_ai_to_tool_objects(cleaned)
    if ai_objs:
        return ai_objs

    span = _first_json_value(cleaned)
    if span is None:
        return []
    _, _, obj = span
    if isinstance(obj, dict) and 'name' in obj:
        coerced = _coerce_tool_call_dict(obj)
        if coerced:
            return [coerced]
    elif isinstance(obj, list):
        acc = []
        for item in obj:
            if isinstance(item, dict):
                c = _coerce_tool_call_dict(item)
                if c:
                    acc.append(c)
        if acc:
            return acc
    return []


def _openai_tool_calls_from_glaive(
    glaive_calls: List[dict],
    id_base: str,
    counter: List[int],
) -> Tuple[List[Dict[str, Any]], List[str]]:
    """Build OpenAI ``tool_calls`` and parallel list of assigned ids."""
    tool_calls: List[Dict[str, Any]] = []
    ids: List[str] = []
    for g in glaive_calls:
        idx = counter[0]
        counter[0] += 1
        tid = f'{id_base}{idx}'
        ids.append(tid)
        tool_calls.append(
            {
                'id': tid,
                'type': 'function',
                'function': {
                    'name': g['name'],
                    'arguments': _arguments_to_openai_object(g['arguments']),
                },
            }
        )
    return tool_calls, ids


def _merge_spans(spans: List[Tuple[int, int]]) -> List[Tuple[int, int]]:
    if not spans:
        return []
    spans = sorted(spans)
    merged: List[Tuple[int, int]] = []
    for a, b in spans:
        if merged and a <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], b))
        else:
            merged.append((a, b))
    return merged


def _strip_spans(s: str, spans: List[Tuple[int, int]]) -> str:
    if not spans:
        return s
    parts: List[str] = []
    cur = 0
    for a, b in _merge_spans(spans):
        parts.append(s[cur:a])
        cur = b
    parts.append(s[cur:])
    return ''.join(parts).strip()


def _assistant_content_excluding_tools(cleaned: str, glaive_objs: List[dict]) -> Optional[str]:
    """Plain assistant text with tool JSON blobs removed."""
    if not glaive_objs:
        return cleaned.strip() or None
    _, ai_spans = _parse_ai_to_tool_objects(cleaned)
    spans: List[Tuple[int, int]] = list(ai_spans)

    span = _first_json_value(cleaned)
    if span:
        _, _, obj = span
        head = glaive_objs[0].get('name')
        match = False
        if isinstance(obj, dict):
            c = _coerce_tool_call_dict(obj)
            if c and c['name'] == head:
                match = True
        elif isinstance(obj, list) and obj and isinstance(obj[0], dict):
            c0 = _coerce_tool_call_dict(obj[0])
            if c0 and c0['name'] == head:
                match = True
        if match:
            start, end, _ = span
            spans.append((start, end))
    for m in _RE_GLAIVE_TOOL_NAME_ARGS.finditer(cleaned):
        sp = _span_outer_tool_dict(cleaned, m)
        if sp:
            spans.append(sp)
    rest = _strip_spans(cleaned, _merge_spans(spans))
    return rest or None


def _parse_assistant_segment(
    body: str,
    id_base: str,
    counter: List[int],
) -> Tuple[Optional[str], Optional[List[Dict[str, Any]]]]:
    """
    Split assistant *body* into optional plain ``content`` and optional OpenAI ``tool_calls``
    (``id``, ``type``, ``function.name``, ``function.arguments``).
    """
    cleaned = _normalize_ai_to_typos(_strip_glaive_chat_noise(body))
    if not cleaned:
        return None, None

    glaive_objs = _tool_calls_objects_from_body(body)
    if not glaive_objs:
        return cleaned, None

    content = _assistant_content_excluding_tools(cleaned, glaive_objs)
    tool_calls, _ = _openai_tool_calls_from_glaive(glaive_objs, id_base, counter)
    return content, tool_calls


def _looks_like_openai_tool_item(o: Any) -> bool:
    return isinstance(o, dict) and o.get('type') == 'function' and isinstance(o.get('function'), dict)


def _looks_like_glaive_function_obj(o: Any) -> bool:
    return isinstance(o, dict) and 'name' in o and 'parameters' in o


def _normalize_tools(obj: Any) -> Optional[List[Dict[str, Any]]]:
    """Normalize parsed JSON from Glaive ``system`` into OpenAI-style tool list, or ``None``."""
    if obj is None:
        return None
    if isinstance(obj, list):
        if not obj:
            return []
        out: List[Dict[str, Any]] = []
        for item in obj:
            if _looks_like_openai_tool_item(item):
                out.append(item)  # type: ignore[arg-type]
            elif _looks_like_glaive_function_obj(item):
                fn = item
                out.append(
                    {
                        'type': 'function',
                        'function': {
                            'name': fn['name'],
                            'description': fn.get('description', ''),
                            'parameters': fn.get('parameters') or {},
                        },
                    }
                )
            else:
                return None
        return out
    if isinstance(obj, dict):
        if 'tools' in obj and isinstance(obj['tools'], list):
            return _normalize_tools(obj['tools'])
        if 'functions' in obj and isinstance(obj['functions'], list):
            return _normalize_tools(obj['functions'])
        if _looks_like_openai_tool_item(obj):
            return [obj]  # type: ignore[list-item]
        if _looks_like_glaive_function_obj(obj):
            return _normalize_tools([obj])
    return None


def _first_json_value(s: str) -> Optional[tuple[int, int, Any]]:
    """Return ``(start, end, obj)`` for first top-level JSON object/array in *s*, else ``None``."""
    dec = json.JSONDecoder()
    for i, ch in enumerate(s):
        if ch not in '{[':
            continue
        try:
            obj, used = dec.raw_decode(s[i:])
        except json.JSONDecodeError:
            continue
        return i, i + used, obj
    return None


def _glaive_tool_json_blocks(parsed_values: List[Any], indent: int) -> List[str]:
    """Serialize decoded values for round-trip: one ``[...]`` array stays one block; multiple roots use ``\\n\\n``."""
    if len(parsed_values) == 1:
        return [json.dumps(parsed_values[0], indent=indent, ensure_ascii=False)]
    return [json.dumps(x, indent=indent, ensure_ascii=False) for x in parsed_values]


def _rebuild_glaive_system_string(system_prompt: str, parsed_values: List[Any], indent: int) -> str:
    blocks = _glaive_tool_json_blocks(parsed_values, indent)
    blob = '\n\n'.join(blocks)
    sp = system_prompt.strip()
    if sp:
        return f'{sp}\n{blob}'.strip()
    return blob.strip()


def _canonical_glaive_system_for_compare(s: str) -> str:
    """Re-parse top-level JSON in *s* and re-emit with ``sort_keys`` + indent 2 (Unicode literal, stable layout)."""
    s = s.replace('\r\n', '\n').strip()
    n = len(s)
    j = 0
    while j < n and s[j] not in '{[':
        j += 1
    prompt = s[:j].strip()
    dec = json.JSONDecoder()
    i = j
    objs: List[Any] = []
    while i < n:
        while i < n and s[i] in ' \t\r\n':
            i += 1
        if i >= n or s[i] not in '{[':
            break
        try:
            obj, used = dec.raw_decode(s[i:])
        except json.JSONDecodeError:
            break
        objs.append(obj)
        i += used
    if not objs:
        return s
    tail = '\n\n'.join(
        json.dumps(o, sort_keys=True, indent=2, ensure_ascii=False) for o in objs
    )
    if prompt:
        return f'{prompt}\n{tail}'.strip()
    return tail.strip()


def _assert_glaive_system_roundtrip(
    s_after_system_label: str,
    system_prompt: str,
    parsed_values: List[Any],
) -> None:
    """
    Exit if we cannot reproduce *s_after_system_label* from ``system_prompt`` + re-dumped JSON.

    1) Exact string match (indent 2 or 4).
    2) Else **canonical** match: re-parse and re-serialize all top-level JSON with ``sort_keys`` so
       indentation and ``\\uXXXX`` vs literal Unicode differences are ignored.
    """
    orig = s_after_system_label.replace('\r\n', '\n')
    for indent in (2, 4):
        rebuilt = _rebuild_glaive_system_string(system_prompt, parsed_values, indent).replace('\r\n', '\n')
        if rebuilt == orig:
            return
    reb2 = _rebuild_glaive_system_string(system_prompt, parsed_values, 2).replace('\r\n', '\n')
    if _canonical_glaive_system_for_compare(orig) == _canonical_glaive_system_for_compare(reb2):
        return
    print(
        'glaive system round-trip failed: rebuilt string != original (strict and canonical compare)',
        file=sys.stderr,
    )
    print('--- original (after SYSTEM: strip) ---', file=sys.stderr)
    print(orig[:2000], file=sys.stderr)
    print('--- rebuilt (indent=2) ---', file=sys.stderr)
    print(_rebuild_glaive_system_string(system_prompt, parsed_values, 2)[:2000], file=sys.stderr)
    sys.exit(1)


def _parse_glaive_system(system: Optional[str]) -> tuple[str, Optional[List[Dict[str, Any]]]]:
    """
    Split Glaive ``system`` into a plain system prompt and OpenAI-style ``tools``.

    Typical layout: optional ``SYSTEM:`` line(s) of prose, then one or more **adjacent** JSON values
    (each ``{...}`` tool spec, or a single ``[...]`` array of tools). Blank lines between objects are
    ignored—equivalent in spirit to joining objects into one JSON array and parsing once, but implemented
    by repeated ``JSONDecoder.raw_decode`` so we never mutate the source string with ``\\n\\n`` → ``,``.
    """
    if not system or not str(system).strip():
        return '', None
    s = str(system).strip()
    s = _SYSTEM_LABEL.sub('', s, count=1).strip()

    n = len(s)
    j = 0
    while j < n and s[j] not in '{[':
        j += 1
    if j >= n:
        return s, None

    system_prompt = s[:j].strip()
    dec = json.JSONDecoder()
    i = j
    parsed_values: List[Any] = []
    while i < n:
        while i < n and s[i] in ' \t\r\n':
            i += 1
        if i >= n:
            break
        if s[i] not in '{[':
            break
        try:
            obj, used = dec.raw_decode(s[i:])
        except json.JSONDecodeError:
            if not parsed_values:
                return s.strip(), None
            break
        parsed_values.append(obj)
        i += used

    if not parsed_values:
        return s, None

    if len(parsed_values) == 1:
        tools = _normalize_tools(parsed_values[0])
    else:
        tools = _normalize_tools(parsed_values)
    if tools is None:
        return s.strip(), None
    _assert_glaive_system_roundtrip(s, system_prompt, parsed_values)
    return system_prompt, tools


_COMPRESS_CHAT_BLANKS = re.compile(r'\n{3,}')


def _normalize_glaive_chat_compare(s: str) -> str:
    s = _strip_glaive_chat_noise(s)
    s = s.replace('\r\n', '\n').strip()
    return _COMPRESS_CHAT_BLANKS.sub('\n\n', s)


def _openai_tool_call_to_glaive_json_line(tc: Dict[str, Any]) -> str:
    fn = tc.get('function') or {}
    name = fn.get('name', '')
    arguments = fn.get('arguments', '{}')
    if not isinstance(arguments, str):
        arguments = json.dumps(arguments, ensure_ascii=False)
    return json.dumps({'name': name, 'arguments': arguments}, ensure_ascii=False)


def _rebuild_glaive_chat_from_messages(
    messages: List[Dict[str, Any]],
    *,
    json_first_assistant: bool,
    segment_sep: str = '\n\n',
) -> str:
    """Inverse of ``_glaive_chat_to_messages`` (best-effort) for round-trip checks."""
    segs: List[str] = []
    for m in messages:
        role = m.get('role')
        if role == 'user':
            segs.append(f'USER: {m.get("content", "")}')
        elif role == 'assistant':
            tcs = m.get('tool_calls') or []
            c = m.get('content')
            ctext = str(c).strip() if c is not None and str(c).strip() else ''
            json_lines = '\n'.join(_openai_tool_call_to_glaive_json_line(tc) for tc in tcs) if tcs else ''
            fc = '<functioncall> '
            if json_lines and ctext:
                jblob = f'{fc}{json_lines}'
                body = f'{jblob}\n{ctext}' if json_first_assistant else f'{ctext}\n{jblob}'
            elif json_lines:
                body = f'{fc}{json_lines}'
            else:
                body = ctext
            segs.append(f'ASSISTANT: {body}')
        elif role == 'tool':
            segs.append(f'FUNCTION RESPONSE: {m.get("content", "")}')
        elif role == 'system':
            segs.append(f'SYSTEM: {m.get("content", "")}')
        else:
            segs.append(f'USER: {m.get("content", "")}')
    return segment_sep.join(segs)


def _messages_stable_json(msgs: List[Dict[str, Any]]) -> str:
    return json.dumps(msgs, ensure_ascii=False, sort_keys=True, default=str)


def _assert_glaive_chat_roundtrip(chat: str, messages: List[Dict[str, Any]]) -> None:
    """
    Exit unless *messages* round-trips to *chat*.

    1) Normalized string equality (noise stripped, blank runs collapsed), trying ``\\n\\n`` / ``\\n``
       joins and both assistant json/text orders.
    2) If that fails, **semantic** check: re-parse the rebuilt transcript and compare stable JSON to
       *messages* (covers ``<functioncall>`` placement and ``arguments`` quoting differences).
    """
    if not chat.strip() or not messages:
        return
    orig = _normalize_glaive_chat_compare(chat)
    want = _messages_stable_json(messages)
    for sep in ('\n\n', '\n'):
        for jf in (True, False):
            raw_reb = _rebuild_glaive_chat_from_messages(messages, json_first_assistant=jf, segment_sep=sep)
            if _normalize_glaive_chat_compare(raw_reb) == orig:
                return
            reparsed = _glaive_chat_to_messages(raw_reb, verify=False)
            if _messages_stable_json(reparsed) == want:
                return
    print('glaive chat round-trip failed: rebuilt transcript != original', file=sys.stderr)
    print('--- original (normalized) ---', file=sys.stderr)
    print(orig[:4000], file=sys.stderr)
    print('--- rebuilt json-first, \\n\\n (normalized) ---', file=sys.stderr)
    print(
        _normalize_glaive_chat_compare(
            _rebuild_glaive_chat_from_messages(messages, json_first_assistant=True, segment_sep='\n\n')
        )[:4000],
        file=sys.stderr,
    )
    sys.exit(1)


def _glaive_chat_to_messages(chat: Optional[str], *, verify: bool = True) -> List[Dict[str, Any]]:
    """
    Turn Glaive ``chat`` into OpenAI-style ``messages`` (tool_calls + tool responses, no row system).

    With ``verify=True`` (default), checks string or semantic round-trip vs. *chat*; failure exits the process.
    """
    messages: List[Dict[str, Any]] = []
    chat = (chat or '').strip()
    if not chat:
        return messages

    parts = _ROLE_HEAD.split(chat)
    id_counter = [0]
    id_base = 'call_'
    pending_tool_call_ids: List[str] = []

    if parts[0].strip():
        messages.append({'role': 'user', 'content': parts[0].strip()})

    for i in range(1, len(parts), 2):
        tag = parts[i].strip().lower()
        body = parts[i + 1].strip() if i + 1 < len(parts) else ''
        if not body:
            continue
        if tag == 'assistant':
            content, tool_calls = _parse_assistant_segment(body, id_base, id_counter)
            if not tool_calls and (content is None or not str(content).strip()):
                continue
            msg: Dict[str, Any] = {'role': 'assistant'}
            if tool_calls:
                msg['tool_calls'] = tool_calls
                pending_tool_call_ids.extend(tc['id'] for tc in tool_calls)
            if content is not None and str(content).strip():
                msg['content'] = content
            elif tool_calls:
                msg['content'] = None
            messages.append(msg)
            continue
        if tag in ('function', 'tool'):
            if pending_tool_call_ids:
                tcid = pending_tool_call_ids.pop(0)
            else:
                tcid = f'call_orphan_{id_counter[0]}'
                id_counter[0] += 1
            messages.append(
                {
                    'role': 'tool',
                    'tool_call_id': tcid,
                    'content': body,
                }
            )
            continue
        if tag == 'user':
            messages.append({'role': 'user', 'content': body})
            continue
        if tag == 'system':
            messages.append({'role': 'system', 'content': body})
            continue
        messages.append({'role': 'user', 'content': body})
    if verify:
        _assert_glaive_chat_roundtrip(chat, messages)
    return messages


def _sanity_check_dialog_tool_balance(
    messages: List[Dict[str, Any]],
    *,
    meta: Optional[Any] = None,
    tools: Optional[List[Dict[str, Any]]] = None,
    dictionary: bool = True,
) -> None:
    """
    Same invariants as ``PreTrainedTokenizerBase.readline``: tool messages must match pending
    assistant ``tool_calls``; optionally coerce ``function.arguments`` str/dict like ``dictionary=...``.
    """
    pending_tool_calls = 0
    prev: Optional[Dict[str, Any]] = None
    for message in messages:
        role = message.get('role')
        if role == 'assistant':
            tool_calls = message.get('tool_calls') or []
            pending_tool_calls += len(tool_calls)
            if tool_calls:
                assert tools, f'assistant tool_calls require non-empty tools schema (meta={meta})'
                for tool_call in tool_calls:
                    if 'function' in tool_call:
                        tool_call = tool_call['function']
                    if dictionary and isinstance(tool_call.get('arguments'), str):
                        tool_call['arguments'] = json.loads(tool_call['arguments'])
                    elif not dictionary and isinstance(tool_call.get('arguments'), dict):
                        tool_call['arguments'] = json_encode(tool_call['arguments'])
        elif role == 'tool':
            if pending_tool_calls <= 0:
                prev_s = (
                    json.dumps(prev, ensure_ascii=False, default=str) if prev is not None else '(none)'
                )
                cur_s = json.dumps(message, ensure_ascii=False, default=str)
                print(
                    f'unexpected tool message (meta={meta}):\n'
                    f'  previous: {prev_s}\n'
                    f'  current:  {cur_s}',
                    file=sys.stderr,
                    flush=True,
                )
                sys.exit(1)
            pending_tool_calls -= 1
        prev = message


def _glaive_row_to_messages(
    system: Optional[str],
    chat: Optional[str],
    *,
    meta: Optional[Any] = None,
) -> tuple[List[Dict[str, Any]], Optional[List[Dict[str, Any]]]]:
    system_prompt, tools = _parse_glaive_system(system)
    tail = _glaive_chat_to_messages(chat)
    messages: List[Dict[str, Any]] = []
    if system_prompt:
        messages.append({'role': 'system', 'content': system_prompt})
    messages.extend(tail)
    _sanity_check_dialog_tool_balance(messages, meta=meta, tools=tools, dictionary=True)
    return messages, tools


def _iter_source_rows(limit: Optional[int], batch: int) -> Iterator[List[Dict[str, Any]]]:
    off = 0
    total = 0
    while limit is None or total < limit:
        cap = batch if limit is None else min(batch, limit - total)
        if cap <= 0:
            break
        sql = (
            'SELECT id, `system`, `chat`, training FROM `corpus`.`glaiveai:glaive-function-calling-v2` '
            f'ORDER BY id LIMIT {cap} OFFSET {off}'
        )
        chunk = [*MySQL.instance.query(sql, dictionary=True)]
        if not chunk:
            break
        off += len(chunk)
        total += len(chunk)
        yield chunk


def convert_glaive_to_rlhf() -> None:
    """Read flat Glaive rows from MySQL; write RLHF-style ``messages`` into ``corpus.rlhf``."""
    limit = int(os.environ['CONVERT_LIMIT']) if os.environ.get('CONVERT_LIMIT') else None
    batch = int(os.environ.get('CONVERT_BATCH', '2000'))

    total_rows = 0
    for chunk in _iter_source_rows(limit, batch):
        mysql_rows: List[Dict[str, Any]] = []
        for row in chunk:
            messages, tools = _glaive_row_to_messages(
                row.get('system'), row.get('chat'), meta=row.get('id')
            )
            if len(messages) < 2:
                continue
            safe_messages = json.loads(
                json.dumps(_mysql_json_safe(messages), ensure_ascii=False, allow_nan=False)
            )
            row_d: Dict[str, Any] = {
                'id': int(row['id']),
                'messages': safe_messages,
                'training': int(row.get('training') or 0),
            }
            if tools is not None:
                row_d['tools'] = json.loads(
                    json.dumps(_mysql_json_safe(tools), ensure_ascii=False, allow_nan=False)
                )
            mysql_rows.append(row_d)
        if mysql_rows:
            total_rows += MySQL.instance.load_data('corpus.rlhf', mysql_rows, ignore=True)
            print(f'convert-rlhf: +{len(mysql_rows)} rows (cumulative rowcount {total_rows})', flush=True)

    print(
        'convert-rlhf done. dest=corpus.rlhf source=corpus.glaiveai:glaive-function-calling-v2 '
        f'total_rowcount={total_rows}',
        flush=True,
    )


# Set-Location E:\github\assets\data\chat; $q = "SELECT JSON_OBJECT('id', id, 'messages', messages, 'tools', tools, 'meta', meta, 'training', training) FROM corpus.rlhf"; mysql -h 127.0.0.1 -u $env:USERNAME corpus -N -r -e $q | Set-Content -Path .\messages.jsonl -Encoding utf8
# mysql -h 127.0.0.1 -u "$USER" corpus -N -r --default-character-set=utf8mb4 -e "$q" | iconv -t UTF-8 > messages.jsonl
if __name__ == '__main__':
    convert_glaive_to_rlhf()
