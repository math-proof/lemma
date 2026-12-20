import json, re, os
from itertools import takewhile
from datetime import datetime
from string import Template
from patch import Inject
from std import computed, json_encode, batch_map
from transformers.tokenization_utils_base import PreTrainedTokenizerBase
from transformers import AutoTokenizer
from transformers.utils import CONFIG_NAME

# Dynamic symbolic probing, under the assumption that messages consist of:
# bos = begin of sequence

# boS = begin of system/developer (tool prompt can sometimes appear before system prompt)
# Sp  = system prompt: ${system.content}
# Tp  = tool prompt: {tools}
# eoS = end of system/developer

# bou = begin of user
# up  = user prompt: ${user.content}
# eou = end of user

# boa = begin of assistant
# CT = empty closing thinking block for the assistant that is not in the last turn
# ac = assistant content: ${assistant.content}
# tc = tool call: {tool_call}
# tr = tool response: ${tool_response}
# rc = reasoning content: ${assistant.analysis}
# eoa = end of assistant

# bor = begin of reasoning
# eor = end of reasoning

# BOC = begin of tool calls
# EOC = end of tool calls

# boC = begin of tool call
# eoC = end of tool call

# boN = begin of name
# eoN = end of name

# boA = begin of arguments
# eoA = end of arguments

# boR = begin of tool response
# eoR = end of tool response

# boT = begin of tool
# eoT = end of tool

# eod = end of document (deliberately no end of sequence)


def max_prefix(a, b):
    return ''.join([x for x, _ in takewhile(lambda xy: xy[0] == xy[1], zip(a, b))])

def max_suffix(a, b):
    return ''.join(reversed([x for x, _ in takewhile(lambda xy: xy[0] == xy[1], zip(reversed(a), reversed(b)))]))

def rstrip(string, end):
    if end:
        assert string.endswith(end)
        return string[:-len(end)]
    return string

def lstrip(string, begin):
    if begin:
        assert string.startswith(begin)
        return string[len(begin):]
    return string

def template_replace(template, pattern, replacement):
    assert pattern, "pattern must not be empty"
    indices = []
    start = 0
    while (idx := template.find(pattern, start)) != -1:
        indices.append((idx, idx + len(pattern)))
        start = idx + len(pattern)
    assert indices, f"pattern not found: {pattern!r}"

    parts = []
    cursor = 0
    for left, right in indices:
        parts.append(template[cursor:left].replace("$", "$$"))
        parts.append(replacement)
        cursor = right
    parts.append(template[cursor:].replace("$", "$$"))
    return Template(''.join(parts))

@Inject
class PreTrainedTokenizerBase:
    @computed
    def strftime_now_format(self):
        if (chat_template := self.chat_template) and (m := re.search(r"strftime_now\((.*?)\)", chat_template)):
            return json.loads(m[1])

    @computed
    def extra_kwargs(self):
        kwargs = {'tokenize': False}
        if strftime_now_format := self.strftime_now_format:
            kwargs['strftime_now'] = lambda _: strftime_now_format
        return kwargs

    @computed
    def begin_of_sequence(self):
        bos_bou_up_eou = self.apply_chat_template([{'role': 'user', 'content': '${user.content}'}], **self.extra_kwargs)
        bos = bos_bou_up_eou[:bos_bou_up_eou.rindex(self.begin_of_user)]
        if bos.endswith(self.end_of_system):
            i = bos.rindex(self.begin_of_system)
            bos = bos[:i]
        return bos

    @computed
    def end_of_document(self):
        bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa_eod = self.bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa_eod
        eoa = self.end_of_assistant
        for L in range(len(bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa_eod)):
            # L is the length of eod (end of document)
            eod = bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa_eod[-L:] if L else ''
            bos_boS_Sp_eoS_bou_up_eou_boa_Tac_eos = rstrip(bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa_eod, eod)
            if bos_boS_Sp_eoS_bou_up_eou_boa_Tac_eos.endswith(eoa):
                return eod
        else:
            raise ValueError("end_of_document not found, please check the chat template structure!")

    @computed
    def begin_of_system(self):
        return self.system_prompt_structure['begin_of_system']

    @computed
    def end_of_system(self):
        messages = [
            {'role': 'system', 'content': '${system.content}'},
        ]
        try:
            bos_boS_Sp_eoS = self.apply_chat_template(messages, **self.extra_kwargs)
            Sp_eoS = bos_boS_Sp_eoS[bos_boS_Sp_eoS.index('${system.content}'):]
            return lstrip(Sp_eoS, '${system.content}')
        except Exception as e:
            messages.append({'role': 'user', 'content': '${user.content}'})
            bos_boS_Sp_eoS_bou_up_eou = self.apply_chat_template(messages, **self.extra_kwargs)
            Sp_eoS_bou_up_eou = bos_boS_Sp_eoS_bou_up_eou[bos_boS_Sp_eoS_bou_up_eou.index('${system.content}'):]
            eoS_bou_up_eou = lstrip(Sp_eoS_bou_up_eou, '${system.content}')
            eoS_bou = eoS_bou_up_eou[:eoS_bou_up_eou.index('${user.content}')]
            if '\n' in eoS_bou:
                i = eoS_bou.index('\n') + 1
                return eoS_bou[:i]
            raise ValueError("end_of_system not found, please check the chat template structure!")

    @computed
    def begin_of_user(self):
        return lstrip(self.eoS_bou, self.end_of_system)

    @computed
    def end_of_user(self):
        # for llama: '<|eot_id|>'
        # for deepseek_v32: ''
        # for qwen3 : <|im_end|>\n
        messages = [
            {'role': 'system', 'content': '${system.content}'},
            {'role': 'user', 'content': '${user.content}'},
            {'role': 'assistant', 'content': '${assistant.content}', 'reasoning_content': '${assistant.analysis}', 'reasoning' : '${assistant.analysis}'},
        ]
        bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa = self.apply_chat_template(messages, **self.extra_kwargs)
        bos_boS_Sp_eoS_bou_up_eou_boa_CT_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa = self.apply_chat_template(messages + messages[-2:], **self.extra_kwargs)
        bou_up_eou_boa_bor_rc_eor_ac_eoa = max_suffix(bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa, bos_boS_Sp_eoS_bou_up_eou_boa_CT_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa)
        if bou_up_eou_boa_bor_rc_eor_ac_eoa.startswith(self.begin_of_user + '${user.content}'):
            eou_boa_bor_rc_eor_ac_eoa = lstrip(bou_up_eou_boa_bor_rc_eor_ac_eoa, self.begin_of_user + '${user.content}')
            eou_boa_bor = eou_boa_bor_rc_eor_ac_eoa[:eou_boa_bor_rc_eor_ac_eoa.index('${assistant.analysis}')]
            return rstrip(eou_boa_bor, self.boa_bor)
        return lstrip(self.bos_boS_Sp_eoS_bou_up_eou, self.bos_boS + '${system.content}' + self.eoS_bou + '${user.content}')

    @computed
    def begin_of_assistant(self):
        return self.boa_CT_ac_eoa[0]

    @computed
    def end_of_assistant(self):
        return self.boa_CT_ac_eoa[2]

    @computed
    def begin_of_reasoning(self):
        bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa = self.bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa
        if '${assistant.analysis}' in bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa:
            index = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa.rindex('${assistant.analysis}')
            bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa[:index]
            boa = self.begin_of_assistant
            boa_bor = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor[bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor.rindex(boa):]
            return lstrip(boa_bor, boa)

    @computed
    def end_of_reasoning(self):
        bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa = self.bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa
        if '${assistant.analysis}' in bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa:
            index = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa.rindex('${assistant.analysis}')
            eor_ac_eoa = lstrip(bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa[index:], '${assistant.analysis}')
            return eor_ac_eoa[:eor_ac_eoa.index('${assistant.content}')]

    @computed
    def begin_of_tool_calls(self):
        start, _ = self.bounds_of_repeated_tool_calls
        return self.BOC_boC_tc_eoC_boC_tc_eoC_EOC[:start]

    @computed
    def end_of_tool_calls(self):
        _, end = self.bounds_of_repeated_tool_calls
        return self.BOC_boC_tc_eoC_boC_tc_eoC_EOC[end:]

    @computed
    def begin_of_tool_call(self):
        boC_tc_eoC = self.boC_tc_eoC
        boC = boC_tc_eoC[:boC_tc_eoC.index('${name}')]
        if '\n' in boC:
            boC = boC[:boC.rindex('\n') + 1]
        return boC

    @computed
    def end_of_tool_call(self):
        return self.tool_call_struct['end_of_tool_call']

    @computed
    def begin_of_name(self):
        return self.tool_call_struct['begin_of_name']
    
    @computed
    def end_of_name(self):
        return self.tool_call_struct['end_of_name']
    
    @computed
    def begin_of_arguments(self):
        return self.tool_call_struct['begin_of_arguments']

    @computed
    def end_of_arguments(self):
        return self.tool_call_struct['end_of_arguments']

    @computed
    def begin_of_key(self):
        return self.tool_call_struct['begin_of_key']

    @computed
    def end_of_key(self):
        return self.tool_call_struct['end_of_key']

    @computed
    def begin_of_value(self):
        return self.tool_call_struct['begin_of_value']

    @computed
    def end_of_value(self):
        return self.tool_call_struct['end_of_value']

    @computed
    def begin_of_tool(self):
        return self.sentinels_of_tool_response['begin_of_tool']

    @computed
    def end_of_tool(self):
        return self.sentinels_of_tool_response['end_of_tool']

    @computed
    def begin_of_tool_response(self):
        return self.sentinels_of_tool_response['begin_of_tool_response']

    @computed
    def end_of_tool_response(self):
        return self.sentinels_of_tool_response['end_of_tool_response']

    @computed
    def system_prompt_structure(self):
        bos_boS_Sp_eoS_bou_up_eou = self.bos_boS_Sp_eoS_bou_up_eou
        bos_boS = bos_boS_Sp_eoS_bou_up_eou[:bos_boS_Sp_eoS_bou_up_eou.index('${system.content}')]
        bos_bou_up_eou_eod = self.bos_bou_up_eou_eod
        bos = bos_bou_up_eou_eod[:bos_bou_up_eou_eod.rindex(self.begin_of_user)]
        if bos_boS.startswith(bos):
            boS = bos_boS[len(bos):]
            Sp = None
        else:
            bos_boS_Sp = rstrip(bos, self.end_of_system)
            Sp = lstrip(bos_boS_Sp, bos_boS)
            boS = bos_boS
        return {
            'begin_of_system': boS,
            'system_prompt': Sp,
        }
        
    @computed
    def system_prompt(self):
        return self.system_prompt_structure['system_prompt']

    @computed
    def closing_think_block(self):
        return self.boa_CT_ac_eoa[1]

    @computed
    def bounds_of_repeated_tool_calls(self):
        string = self.BOC_boC_tc_eoC_boC_tc_eoC_EOC
        anchor = '${name}'
        sep_between_tool_calls = self.sep_between_tool_calls
        indices = [m.start() for m in re.finditer(re.escape(anchor), string)]
        i, j = indices[0], indices[len(indices) // 2]
        sep_len = len(sep_between_tool_calls)
        stride = j - i
        block_len = stride - sep_len
        assert block_len > 0, f"invalid repeated block length: {block_len}"
        # repetition with a fixed separator: [block1][separator][block2], where block2 is shifted by `stride`.
        start = i
        needed_len = 2 * block_len + sep_len
        if start + needed_len > len(string):
            start = len(string) - needed_len
            assert start >= 0, "no contiguous repeated block can fit in string"
        while start > 0:
            if string[start - 1] != string[start - 1 + stride]:
                break
            start -= 1
        # If left expansion overshoots the true separator boundary, nudge start right until separator equality hold.
        upper = len(string) - needed_len
        while start <= upper:
            sep_begin = start + block_len
            mid = sep_begin + sep_len
            if string[sep_begin:mid] == sep_between_tool_calls:
                end = mid + block_len
                break
            start += 1
        else:
            raise RuntimeError("failed to align repeated blocks with separator")
        assert end <= len(string), "repeated block exceeds string boundary"
        assert string[sep_begin:mid] == sep_between_tool_calls, "separator between repeated blocks mismatch"
        assert string[start:sep_begin] == string[mid:end], "detected repeated blocks are not contiguous-equal"
        return start, end

    @computed
    def bos_boS_Sp_eoS_bou_up_eou(self):
        messages = [
            {'role': 'system', 'content': '${system.content}'},
            {'role': 'user', 'content': '${user.content}'},
        ]
        return self.apply_chat_template(messages, **self.extra_kwargs)

    @computed
    def boa_CT_ac_eoa(self):
        messages = [
            {'role': 'system', 'content': '${system.content}'},
            {'role': 'user', 'content': '${user.content}'},
            {'role': 'assistant', 'content': '${assistant.content}'},
            {'role': 'user', 'content': '${user.content}'},
        ]
        bos_boS_Sp_eoS_bou_up_eou = self.apply_chat_template(messages[:2], **self.extra_kwargs)
        bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou = self.apply_chat_template(messages, **self.extra_kwargs)
        bou = self.begin_of_user
        eou = self.end_of_user
        if bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou.startswith(bos_boS_Sp_eoS_bou_up_eou):
            boa_ac_eoa_bou_up_eou = lstrip(bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou, bos_boS_Sp_eoS_bou_up_eou)
            boa_ac_eoa = rstrip(boa_ac_eoa_bou_up_eou, bou + '${user.content}' + eou)
            index = boa_ac_eoa.index('${assistant.content}')
            boa = boa_ac_eoa[:index]
            eoa = lstrip(boa_ac_eoa[index:], '${assistant.content}')
            CT = ''
        else:
            # bos_boS_Sp_eoS_bou_up_eou ends with a starting thinking block
            bos_boS_Sp_eoS_bou_up_eou_boa_bor = bos_boS_Sp_eoS_bou_up_eou
            bos_boS_Sp_eoS_bou_up_eou_boa_CT_ac_eoa_bou_up_eou_boa_bor = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou
            bou_up_eou_boa_bor = max_suffix(bos_boS_Sp_eoS_bou_up_eou_boa_bor, bos_boS_Sp_eoS_bou_up_eou_boa_CT_ac_eoa_bou_up_eou_boa_bor)
            bos_boS_Sp_eoS_bou_up_eou_boa_CT_ac_eoa = rstrip(bos_boS_Sp_eoS_bou_up_eou_boa_CT_ac_eoa_bou_up_eou_boa_bor, bou_up_eou_boa_bor)
            index = bos_boS_Sp_eoS_bou_up_eou_boa_CT_ac_eoa.index('${assistant.content}')
            eoa = lstrip(bos_boS_Sp_eoS_bou_up_eou_boa_CT_ac_eoa[index:], '${assistant.content}')
            bos_boS_Sp_eoS_bou_up_eou_boa_CT = rstrip(bos_boS_Sp_eoS_bou_up_eou_boa_CT_ac_eoa, '${assistant.content}' + eoa)
            up_eou = "${user.content}" + eou
            index = bos_boS_Sp_eoS_bou_up_eou_boa_CT.rindex(up_eou)
            boa_CT = lstrip(bos_boS_Sp_eoS_bou_up_eou_boa_CT[index:], up_eou)
            eor = self.end_of_reasoning
            assert boa_CT.endswith(eor)
            boa = max_prefix(boa_CT[:-len(eor)], self.boa_bor)
            CT = boa_CT[-len(eor):]
        return boa, CT, eoa

    @computed
    def boa_bor(self):
        bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa = self.bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa
        bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa[:bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa.rindex('${assistant.analysis}')]
        return lstrip(bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor[bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor.rindex('${user.content}'):], "${user.content}")

    # return begin_of_assistant + begin_of_reasoning depending on whether enable_thinking is set
    @computed
    def generation_prompt(self):
        messages = [
            {'role': 'system', 'content': '${system.content}'},
            {'role': 'user', 'content': '${user.content}'},
        ]
        bos_boS_Sp_eoS_bou_up_eou = self.bos_boS_Sp_eoS_bou_up_eou
        bos_boS_Sp_eoS_bou_up_eou_boa = self.apply_chat_template(
            messages,
            add_generation_prompt=True,
            **self.tokenizer_kwargs,
            **self.extra_kwargs
        )
        if boa := lstrip(bos_boS_Sp_eoS_bou_up_eou_boa, bos_boS_Sp_eoS_bou_up_eou):
            return boa
        # for qwen3: '<|im_start|>assistant\n'
        # for llama3: '<|start_header_id|>assistant<|end_header_id|>\n\n'
        bos_boS_Sp_eoS_bou_up_eou_boa_ac_eot_eos = self.bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa_eod
        boa_ac_eoa_eod = lstrip(bos_boS_Sp_eoS_bou_up_eou_boa_ac_eot_eos, bos_boS_Sp_eoS_bou_up_eou)
        boa_ac_eoa = rstrip(boa_ac_eoa_eod, self.end_of_document)
        index = boa_ac_eoa.index('${assistant.content}')
        return boa_ac_eoa[:index].strip()

    @computed
    def generation_prompt_ids(self):
        # for llama: ids of '<|start_header_id|>assistant<|end_header_id|>\n\n'
        return self.encode(self.generation_prompt, add_special_tokens=False)

    @computed
    def newline_token_id(self):
        if len(newline := self.encode("\n", add_special_tokens=False)) == 1:
            return newline[0]

    @computed
    def bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa_eod(self):
        messages = [
            {'role': 'system', 'content': '${system.content}'},
            {'role': 'user', 'content': '${user.content}'},
            {'role': 'assistant', 'content': '${assistant.content}', 'reasoning': '${assistant.analysis}', 'reasoning_content': '${assistant.analysis}'},
        ]
        return self.apply_chat_template(messages, **self.extra_kwargs)

    @computed
    def bos_boS(self):
        bos_boS_Sp_eoS_bou_up_eou = self.bos_boS_Sp_eoS_bou_up_eou
        return bos_boS_Sp_eoS_bou_up_eou[:bos_boS_Sp_eoS_bou_up_eou.index('${system.content}')]

    @computed
    def eoS_bou(self):
        eoS_bou_up_eou = lstrip(self.bos_boS_Sp_eoS_bou_up_eou, self.bos_boS + '${system.content}')
        return eoS_bou_up_eou[:eoS_bou_up_eou.index('${user.content}')]

    @computed
    def bos_boS_Sp_eoS_bou_up_eou_boa_Taa(self):
        return rstrip(rstrip(self.bos_boS_Sp_eoS_bou_up_eou_boa_bor_rc_eor_ac_eoa_eod, self.end_of_document), self.eos_token)

    @computed
    def bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Tac_eoa_eod(self):
        messages = [
            {'role': 'system', 'content': '${system.content}'},
            {'role': 'user', 'content': '${user.content}'},
            {'role': 'assistant', 'content': '${assistant.content}'},
        ]
        return self.apply_chat_template(messages + messages[1:], **self.extra_kwargs)

    @computed
    def bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_bor_rc_eor_ac_eoa(self):
        messages = [
            {'role': 'system', 'content': '${system.content}'},
            {'role': 'user', 'content': '${user.content}'},
            {'role': 'assistant', 'content': '${assistant.content}', 'reasoning': '${assistant.analysis}', 'reasoning_content': '${assistant.analysis}'},
        ]
        return self.apply_chat_template(messages + messages[1:], **self.extra_kwargs)

    @computed
    def bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa(self):
        return rstrip(rstrip(self.bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Tac_eoa_eod, self.end_of_document), self.eos_token)

    @computed
    def bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Tac_eoa_eod(self):
        messages = [
            {'role': 'system', 'content': '${system.content}'},
            {'role': 'user', 'content': '${user.content}'},
            {'role': 'assistant', 'content': '${assistant.content}'},
        ]
        return self.apply_chat_template(messages + messages[1:] * 2, **self.extra_kwargs)

    @computed
    def bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa(self):
        return rstrip(rstrip(self.bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Tac_eoa_eod, self.end_of_document), self.eos_token)

    @computed
    def chat_template_structure(self):
        # https://cookbook.openai.com/articles/openai-harmony
        bos_boS_Sp_eoS_bou_up_eou_boa_Taa = self.bos_boS_Sp_eoS_bou_up_eou_boa_Taa
        bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa = self.bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa
        if bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa.startswith(bos_boS_Sp_eoS_bou_up_eou_boa_Taa):
            bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa
            bos_boS_Sp_eoS_bou_up_eou_boa_ac = bos_boS_Sp_eoS_bou_up_eou_boa_Taa
            eoa_bou_up_eou_boa_ac = lstrip(bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac, bos_boS_Sp_eoS_bou_up_eou_boa_ac)
            bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa = self.bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa
            bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa
            assert bos_boS_Sp_eoS_bou_up_eou_boa_ac == rstrip(bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac, eoa_bou_up_eou_boa_ac * 2)
            T = ''
        else:
            bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa = self.bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa
            bou_up_eou_boa_ac_eoa_len = len(bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa) - len(bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa)
            assert bou_up_eou_boa_ac_eoa_len == len(bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa) - len(bos_boS_Sp_eoS_bou_up_eou_boa_Taa)
            possible_lengths = []
            for L in range(0, len(bos_boS_Sp_eoS_bou_up_eou_boa_Taa)):
                # if L is the length of bos_boS_Sp_eoS
                bou_up_eou_boa_Taa = bos_boS_Sp_eoS_bou_up_eou_boa_Taa[L:]
                bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa[L:]
                bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa[L:]
                bou_up_eou_boa_ac_eoa = bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa[:bou_up_eou_boa_ac_eoa_len]
                assert len(bou_up_eou_boa_ac_eoa) == bou_up_eou_boa_ac_eoa_len
                if bou_up_eou_boa_Taa == lstrip(bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa, bou_up_eou_boa_ac_eoa):
                    if len(bou_up_eou_boa_Taa) >= bou_up_eou_boa_ac_eoa_len:
                        if bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa.startswith(bou_up_eou_boa_ac_eoa * 2):
                            possible_lengths.append(L)
            for L in reversed(possible_lengths):
                bos_boS_Sp_eoS = bos_boS_Sp_eoS_bou_up_eou_boa_Taa[:L]
                bou_up_eou_boa_Taa = bos_boS_Sp_eoS_bou_up_eou_boa_Taa[L:]
                bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa[L:]
                bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa = bos_boS_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa[L:]
                bou_up_eou_boa_ac_eoa = bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa[:bou_up_eou_boa_ac_eoa_len]
                assert bou_up_eou_boa_Taa == lstrip(bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa, bou_up_eou_boa_ac_eoa)
                assert bou_up_eou_boa_Taa == lstrip(bou_up_eou_boa_ac_eoa_bou_up_eou_boa_ac_eoa_bou_up_eou_boa_Taa, bou_up_eou_boa_ac_eoa * 2)
                assert len(bou_up_eou_boa_ac_eoa) == bou_up_eou_boa_ac_eoa_len
                bou_up_eou_boa = max_prefix(bou_up_eou_boa_ac_eoa, bou_up_eou_boa_Taa)
                if len(bou_up_eou_boa) == len(bou_up_eou_boa_ac_eoa):
                    T = ''
                else:
                    ac_eoa = lstrip(bou_up_eou_boa_ac_eoa, bou_up_eou_boa)
                    Tac_eoa = lstrip(bou_up_eou_boa_Taa, bou_up_eou_boa)
                    T = rstrip(Tac_eoa, ac_eoa)
                return bos_boS_Sp_eoS, T
            else:
                raise ValueError("chat_template_structure not found, please check the chat template structure!")

    @computed
    def sep_between_tool_calls(self):
        return "\n"
    
    @computed
    def sep_between_tool_responses(self):
        return "\n"

    @computed
    def sep_between_arguments(self):
        return self.tool_call_struct['sep_between_arguments']

    @computed
    def sep_after_arguments(self):
        return self.tool_call_struct['sep_after_arguments']

    @computed
    def sep_after_assistant(self):
        eos = self.eos_token
        eoa = self.end_of_assistant
        return eoa[len(eos):] if eoa.startswith(eos) else ''

    @computed
    def sep_between_key_value(self):
        return self.tool_call_struct['sep_between_key_value']

    @computed
    def arguments(self):
        return {
            "${stringField}": "${stringFieldValue}",
            "${numberField}": "${numberFieldValue}",
            "${integerField}": "${integerFieldValue}",
            "${booleanField}": "${booleanFieldValue}",
            "${arrayField}": ["${arrayFieldValue}"],
            "${objectField}": {"${objectFieldKey}" : "${objectFieldValue}"},
        }

    @computed
    def tool_prompt_struct(self):
        messages = [
            {'role': 'system', 'content': '${system.content}'},
            {'role': 'user', 'content': '${user.content}'},
            {'role': 'assistant', 'content': '${assistant.content}'},
            {'role': 'user', 'content': '${user.content}'},
        ]
        bos = self.begin_of_sequence
        bou = self.begin_of_user
        eou = self.end_of_user
        eoa = self.end_of_assistant
        boa = self.begin_of_assistant
        eoS = self.end_of_system
        boS = self.begin_of_system
        Sp = '${system.content}'
        up = '${user.content}'
        ac = '${assistant.content}'
        tool = {
            'type': 'function', 
            'function': {
                'name' : '${name}', 
                'description': '', 
                'parameters' : {
                    "type": "object",
                    "${stringField}": {"type": "string"},
                    "${numberField}": {"type": "number"},
                    "${integerField}": {"type": "integer"},
                    "${booleanField}": {"type": "boolean"},
                    "${arrayField}": {"type": "array"},
                    "${objectField}": {"type": "object"},
                }
            }
        }
        bos_boS_Sp_Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou = self.apply_chat_template(messages, tools=[tool] * 2, **self.extra_kwargs)
        Sp_Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou = lstrip(bos_boS_Sp_Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou, bos + boS)
        if Sp_Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou.startswith(Sp):
            Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou = lstrip(Sp_Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou, Sp)
            if (bor := self.begin_of_reasoning) and Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou.endswith(boa + bor):
                Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou = rstrip(Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou, boa + bor)
            Tp = rstrip(Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou, eoS + bou + up + eou + boa + self.closing_think_block + ac + eoa + bou + up + eou)
            tools_before_system = False
        else:
            Tp_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou = Sp_Tp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou
            i = Tp_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou.index(Sp)
            Tp = Tp_Sp_eoS_bou_up_eou_boa_ac_eoa_bou_up_eou[:i]
            tools_before_system = True
        if (count := Tp.count(tool_json := json_encode(tool))) and count == 2:
            def encode_tool(tool):
                return json_encode(tool)
        elif (count := Tp.count(tool_json := json_encode(tool['function']))) and count == 2:
            def encode_tool(tool):
                return json_encode(tool['function'])
        else:
            for indent in (2, 4):
                tool_json = json_encode(tool, indent=indent)
                indentation = " " * indent
                tool_json = indentation + tool_json.replace("\n", "\n" + indentation)
                if (count := Tp.count(tool_json)) and count == 2:
                    i = Tp.index(tool_json)
                    j = i + len(tool_json) + Tp[i + len(tool_json):].index(tool_json)
                    sep = Tp[i + len(tool_json):j]
                    assert sep == ",\n"
                    tool_jsonl = "[\n" + tool_json + sep + tool_json + "\n]"
                    return {
                        'tools_before_system': tools_before_system,
                        'tool_prompt': template_replace(Tp, tool_jsonl, "${tools}"),
                        'format_tools': lambda tools: json_encode(tools, indent=indent),
                    }
            else:
                raise Exception(f'unknown format {Tp}')
        i = Tp.index(tool_json)
        j = i + len(tool_json) + Tp[i + len(tool_json):].index(tool_json)
        sep = Tp[i + len(tool_json):j]
        assert sep == "\n"
        tool_jsonl = tool_json + sep + tool_json
        return {
            'tools_before_system': tools_before_system,
            'tool_prompt': template_replace(Tp, tool_jsonl, "${tools}"),
            'format_tools': lambda tools: "\n".join(encode_tool(tool) for tool in tools),
        }

    @computed
    def tools_before_system(self):
        return self.tool_prompt_struct['tools_before_system']

    @computed
    def format_tools(self):
        return self.tool_prompt_struct['format_tools']

    @computed
    def tool_prompt(self):
        return self.tool_prompt_struct['tool_prompt']

    def format_tool_prompt(self, tools):
        return self.tool_prompt.substitute(tools=self.format_tools(tools))

    def format_tool_response(self, content):
        if self.lstrip_tool_content:
            content = content.lstrip()
        if self.rstrip_tool_content:
            content = content.rstrip()
        return self.begin_of_tool_response + content + self.end_of_tool_response

    @computed
    def strip_content(self):
        content = self.fetch_bos_boS_Sp_eoS_bou_up_eou_boa_BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT(True)
        def infer_strip_flags(placeholder):
            if f' {placeholder} ' in content:
                # both sides already padded by template, preserve both sides
                return False, False
            if f' {placeholder}' in content:
                # left side padded by template
                return True, False
            if f'{placeholder} ' in content:
                # right side padded by template
                return False, True
            # no surrounding template padding, strip both sides by default
            return True, True

        lstrip_system_content, rstrip_system_content = infer_strip_flags('${system.content}')
        lstrip_user_content, rstrip_user_content = infer_strip_flags('${user.content}')
        lstrip_assistant_content, rstrip_assistant_content = infer_strip_flags('${assistant.content}')
        lstrip_tool_content, rstrip_tool_content = infer_strip_flags('${tool_response}')
        return {
            'lstrip_system_content': lstrip_system_content,
            'rstrip_system_content': rstrip_system_content,
            'lstrip_user_content': lstrip_user_content,
            'rstrip_user_content': rstrip_user_content,
            'lstrip_assistant_content': lstrip_assistant_content,
            'rstrip_assistant_content': rstrip_assistant_content,
            'lstrip_tool_content': lstrip_tool_content,
            'rstrip_tool_content': rstrip_tool_content,
        }

    @computed
    def lstrip_system_content(self):
        return self.strip_content['lstrip_system_content']

    @computed
    def rstrip_system_content(self):
        return self.strip_content['rstrip_system_content']

    @computed
    def lstrip_user_content(self):
        return self.strip_content['lstrip_user_content']

    @computed
    def rstrip_user_content(self):
        return self.strip_content['rstrip_user_content']

    @computed
    def lstrip_assistant_content(self):
        return self.strip_content['lstrip_assistant_content']

    @computed
    def rstrip_assistant_content(self):
        return self.strip_content['rstrip_assistant_content']

    @computed
    def lstrip_tool_content(self):
        return self.strip_content['lstrip_tool_content']

    @computed
    def rstrip_tool_content(self):
        return self.strip_content['rstrip_tool_content']

    @computed
    def tool_call_struct(self):
        BOC = self.begin_of_tool_calls
        EOC = self.end_of_tool_calls
        boC = self.begin_of_tool_call
        tc_eoC_boC_tc_eoC = rstrip(lstrip(self.BOC_boC_tc_eoC_boC_tc_eoC_EOC, BOC + boC), EOC)
        index = tc_eoC_boC_tc_eoC.index(boC)
        tc_eoA_eoC = rstrip(tc_eoC_boC_tc_eoC[:index], self.sep_between_tool_calls)
        boC_tc_eoC = tc_eoC_boC_tc_eoC[index:]
        assert tc_eoA_eoC == lstrip(boC_tc_eoC, boC)
        boN = tc_eoA_eoC[:tc_eoA_eoC.index('${name}')]
        tc_eoA_eoC = lstrip(tc_eoA_eoC, boN + '${name}')
        indices = []
        eoK_boV = []
        for key, value in self.arguments.items():
            index_k = tc_eoA_eoC.index(key)
            if not isinstance(value, str):
                value = json_encode(value)
            index_v = tc_eoA_eoC.index(value) + len(value)
            assert index_k < index_v, f"invalid index: {index_k} < {index_v}"
            if indices:
                assert index_v > indices[-1][1], f"invalid index: {index_v} < {indices[-1][1]}"
            indices.append((index_k, index_v))
            eoK_boV.append(rstrip(lstrip(tc_eoA_eoC[index_k:index_v], key), value))
        eoV_boK = [tc_eoA_eoC[indices[i][1]:indices[i + 1][0]] for i in range(len(indices) - 1)]
        assert eoK_boV[0] == eoK_boV[1] == eoK_boV[2] == eoK_boV[3] and eoK_boV[4] == eoK_boV[5]
        assert eoV_boK[0] == eoV_boK[1] == eoV_boK[2] == eoV_boK[3] and eoV_boK[3].endswith(eoV_boK[4])
        if "\n" in eoV_boK[3]:
            sep_between_arguments = "\n"  # xml format
        else:
            sep_between_arguments = ", "  # json format
        i = eoV_boK[3].rindex(sep_between_arguments)
        boK = eoV_boK[3][i:]
        eoK = max_prefix(eoK_boV[3], eoK_boV[4])
        boV = {
            True: lstrip(eoK_boV[3], eoK),
            False: lstrip(eoK_boV[4], eoK),
        }
        eoV = {
            True: rstrip(eoV_boK[3], boK),
            False: rstrip(eoV_boK[4], boK),
        }
        boK = lstrip(boK, sep_between_arguments)
        if ' ' in eoK:
            i = eoK.index(' ')
        elif '\n' in eoK:
            i = eoK.index('\n')
        else:
            i = len(eoK)
        sep_between_key_value = eoK[i:]
        eoK = eoK[:i]
        tc = []
        for key, value in self.arguments.items():
            if is_string := isinstance(value, str):
                ...
            else:
                value = json_encode(value)
            tc.append(boK + key + eoK + sep_between_key_value + boV[is_string] + value + eoV[is_string])
        tc = sep_between_arguments.join(tc)
        if '\n' in eoV[True] and '\n' in eoV[False]:
            sep_after_arguments = '\n'
        else:
            sep_after_arguments = ''
        tc += sep_after_arguments
        i = tc_eoA_eoC.index(tc)
        eoN_boA = tc_eoA_eoC[:i]
        eoA_eoC = lstrip(tc_eoA_eoC[i:], tc)
        if '\n' in eoA_eoC:
            i = eoA_eoC.rindex('\n') + 1
        else:
            i = 0
        eoA = eoA_eoC[:i]
        eoC = eoA_eoC[i:]
        if " " in eoN_boA:
            i = eoN_boA.index(" ") + 1
        elif "\n" in eoN_boA:
            i = eoN_boA.index("\n")
        else:
            i = len(eoN_boA)
        eoN = eoN_boA[:i]
        boA = eoN_boA[i:]
        return {
            'begin_of_name': boN,
            'end_of_name': eoN,
            'begin_of_arguments': boA,
            'end_of_arguments': eoA,
            'begin_of_key': boK,
            'end_of_key': eoK,
            'begin_of_value': boV,
            'end_of_value': eoV,
            'end_of_tool_call': eoC,
            'sep_between_arguments': sep_between_arguments,
            'sep_between_key_value': sep_between_key_value,
            'sep_after_arguments': sep_after_arguments,
        }

    def format_tool_call(self, tool_call):
        if 'function' in tool_call:
            tool_call = tool_call['function']
        boN = self.begin_of_name
        eoN = self.end_of_name
        boA = self.begin_of_arguments
        eoA = self.end_of_arguments
        name = tool_call['name']
        arguments = tool_call['arguments']
        if isinstance(arguments, str):
            arguments = json.loads(arguments)
        tc = []
        boK = self.begin_of_key
        eoK = self.end_of_key
        boV = self.begin_of_value
        eoV = self.end_of_value
        boA = self.begin_of_arguments
        sep_between_key_value = self.sep_between_key_value
        sep_between_arguments = self.sep_between_arguments
        for key, value in arguments.items():
            if is_string := isinstance(value, str):
                if sep_between_arguments == ', ':
                    value = json_encode(value)[1:-1]
            elif isinstance(value, bool) and not self.jsonify_bool or value is None and not self.jsonify_null:
                value = str(value)
            else:
                value = json_encode(value)
            tc.append(boK + key + eoK + sep_between_key_value + boV[is_string] + value + eoV[is_string])
        if tc := sep_between_arguments.join(tc):
            tc += self.sep_after_arguments
        tool_call = boN + name + eoN + boA + tc + eoA
        return self.begin_of_tool_call + tool_call + self.end_of_tool_call

    @computed
    def jsonify_bool(self):
        arguments = {**self.arguments}
        arguments['${booleanField}'] = True
        rendered = self.fetch_bos_boS_Sp_eoS_bou_up_eou_boa_BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT(arguments=arguments)
        boK = self.begin_of_key
        eoK = self.end_of_key
        boV = self.begin_of_value[False]
        eoV = self.end_of_value[False]
        prefix = boK + '${booleanField}' + eoK + self.sep_between_key_value + boV
        python_bool = prefix + 'True' + eoV
        json_bool = prefix + 'true' + eoV
        if json_bool in rendered and python_bool not in rendered:
            return True
        if python_bool in rendered and json_bool not in rendered:
            return False
        raise RuntimeError("failed to infer bool rendering style from chat_template probe")

    @computed
    def jsonify_null(self):
        arguments = {**self.arguments}
        arguments['${nullField}'] = None
        rendered = self.fetch_bos_boS_Sp_eoS_bou_up_eou_boa_BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT(arguments=arguments)
        boK = self.begin_of_key
        eoK = self.end_of_key
        boV = self.begin_of_value[False]
        eoV = self.end_of_value[False]
        prefix = boK + '${nullField}' + eoK + self.sep_between_key_value + boV
        python_null = prefix + 'None' + eoV
        json_null = prefix + 'null' + eoV
        if json_null in rendered and python_null not in rendered:
            return True
        if python_null in rendered and json_null not in rendered:
            return False
        raise RuntimeError("failed to infer null rendering style from chat_template probe")

    @computed
    def BOC_boC_tc_eoC_boC_tc_eoC_EOC(self):
        eoa = self.end_of_assistant
        BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT = self.BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT
        rc = '${assistant.analysis}'
        if rc in BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT:
            BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT = lstrip(BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT, self.begin_of_reasoning + rc + self.end_of_reasoning)
        return BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT[:BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT.index(eoa)]

    @computed
    def boC_tc_eoC(self):
        boC_tc_eoC_boC_tc_eoC = rstrip(lstrip(self.BOC_boC_tc_eoC_boC_tc_eoC_EOC, self.begin_of_tool_calls), self.end_of_tool_calls)
        block_len = (len(boC_tc_eoC_boC_tc_eoC) - len(self.sep_between_tool_calls)) // 2
        assert boC_tc_eoC_boC_tc_eoC[:block_len] == boC_tc_eoC_boC_tc_eoC[-block_len:]
        return boC_tc_eoC_boC_tc_eoC[:block_len]

    def fetch_bos_boS_Sp_eoS_bou_up_eou_boa_BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT(self, space=False, arguments=None):
        Sc = '${system.content}'
        uc = '${user.content}'
        aa = '${assistant.analysis}'
        tr = '${tool_response}'
        if space:
            Sc = ' ' + Sc + ' '
            uc = ' ' + uc + ' '
            aa = ' ' + aa + ' '
            tr = ' ' + tr + ' '
        if not arguments:
            arguments = self.arguments
        messages = [
            {'role': 'system', 'content': Sc},
            {'role': 'user', 'content': uc},
            {
                'role': 'assistant', 
                'reasoning_content': aa, 'reasoning': aa,
                'content': '',
                'tool_calls': [{
                    'type': 'function',
                    'id': '{id}',
                    'function': {
                        'name': '${name}',
                        'arguments': arguments,
                    },
                }] * 2,
            },
            *[{'role': 'tool', 'content': tr}] * 2,
        ]
        if space:
            ac = '${assistant.content}'
            ac = ' ' + ac + ' '
            messages.append({'role': 'assistant', 'reasoning_content': aa, 'reasoning': aa, 'content': ac})
        try:
            return self.apply_chat_template(messages, **self.extra_kwargs)
        except Exception as e:
            arguments = json_encode(arguments)
            for i in range(2):
                messages[2]['tool_calls'][i]['function']['arguments'] = self.arguments
            return self.apply_chat_template(messages, **self.extra_kwargs)

    @computed
    def bos_boS_Sp_eoS_bou_up_eou_boa_BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT(self):
        return self.fetch_bos_boS_Sp_eoS_bou_up_eou_boa_BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT()

    @computed
    def BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT(self):
        BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT = lstrip(self.bos_boS_Sp_eoS_bou_up_eou_boa_BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT, self.bos_boS_Sp_eoS_bou_up_eou)
        boa = self.begin_of_assistant
        if BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT.startswith(boa):
            BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT = lstrip(BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT, boa)
        rc = '${assistant.analysis}'
        if rc in BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT:
            bor = self.begin_of_reasoning
            if BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT.startswith(bor):
                BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT = lstrip(BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT, bor)
            BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT = lstrip(BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT, rc + self.end_of_reasoning)
            if BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT.endswith(bor):
                BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT = rstrip(BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT, bor)
        return BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT

    @computed
    def sentinels_of_tool_response(self):
        BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT = self.BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT
        tr_eoR_eoT = BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT[BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT.rindex('${tool_response}'):]
        eoR_eoT = lstrip(tr_eoR_eoT, '${tool_response}')
        eoT = self.end_of_user
        if not eoT:
            i = eoR_eoT.index('\n')
            eoT = eoR_eoT[i:]
        tr = '${tool_response}'
        BOC_boC_tc_eoC_boC_tc_eoC_eoa_boT_boR_tr_eoR_boR = rstrip(BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT, tr_eoR_eoT)
        if eoR := rstrip(eoR_eoT, eoT):
            tr_eoR_boR = BOC_boC_tc_eoC_boC_tc_eoC_eoa_boT_boR_tr_eoR_boR[BOC_boC_tc_eoC_boC_tc_eoC_eoa_boT_boR_tr_eoR_boR.index(tr + eoR):]
            boR = lstrip(tr_eoR_boR, tr + eoR + self.sep_between_tool_responses)
            BOC_boC_tc_eoC_boC_tc_eoC_eoa_boT = rstrip(BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT, boR + tr + eoR + self.sep_between_tool_responses + boR + tr + eoR + eoT)
        else:
            boR = ''
            BOC_boC_tc_eoC_boC_tc_eoC_eoa_boT = BOC_boC_tc_eoC_boC_tc_eoC_eoa_boT_boR_tr_eoR_boR[:BOC_boC_tc_eoC_boC_tc_eoC_eoa_boT_boR_tr_eoR_boR.index(tr + eoR)]
        eoa = self.end_of_assistant
        eoa_boT = BOC_boC_tc_eoC_boC_tc_eoC_eoa_boT[BOC_boC_tc_eoC_boC_tc_eoC_eoa_boT.rindex(eoa):]
        boT = lstrip(eoa_boT, eoa)
        return {
            'begin_of_tool': boT,
            'end_of_tool': eoT,
            'begin_of_tool_response': boR,
            'end_of_tool_response': eoR,
        }

    @computed
    def bos_bou_up_eou_eod(self):
        messages = [
            {'role': 'user', 'content': '${user.content}'},
        ]
        bos_bou_up_eou_eod = self.apply_chat_template(
            messages,
            **self.extra_kwargs
        )
        assert bos_bou_up_eou_eod.count('${user.content}') == 1
        return bos_bou_up_eou_eod

    def batch_detokenize(self, input_ids):
        return [self.detokenize(input_ids) for input_ids in input_ids]

    def detokenize(self, input_ids):
        for i in range(len(input_ids)):
            if input_ids[i] != self.pad_token_id:
                if i:
                    input_ids = input_ids[i:]
                break
        else:
            raise ValueError("all tokens are pad_token_id")
        content = self.decode(input_ids)
        messages = []
        if add_generation_prompt := content.endswith(self.generation_prompt):
            content = rstrip(content, self.generation_prompt)
        bos_boS = self.bos_boS
        if strftime_now_format := self.strftime_now_format:
            index = bos_boS.index(strftime_now_format)
            bos_boS = bos_boS[:index], bos_boS[index + len(strftime_now_format):]
            content = lstrip(content, bos_boS[0])
            index = content.index(bos_boS[1])
            strftime_now = content[:index]
            datetime.strptime(strftime_now, strftime_now_format)
            content = content[index:]
            content = lstrip(content, bos_boS[1])
            tokenizer_kwargs = {**self.tokenizer_kwargs}
            tokenizer_kwargs['strftime_now'] = lambda _ : strftime_now
        else:
            content = lstrip(content, bos_boS)
            tokenizer_kwargs = self.tokenizer_kwargs
        eoS_bou = self.eoS_bou
        index = content.index(eoS_bou)
        system = content[:index]
        messages.append({
            'role' : 'system',
            'content' : system
        })
        content = content[index:]
        content = lstrip(content, eoS_bou)
        content = rstrip(content, self.end_of_user)
        messages.append({
            'role' : 'user',
            'content' : content
        })
        if self.apply_chat_template(messages, add_generation_prompt=add_generation_prompt, **tokenizer_kwargs) != input_ids:
            print(f'''
messages = {messages}
add_generation_prompt = {add_generation_prompt}
self.tokenizer_kwargs = {self.tokenizer_kwargs}
input_ids = {input_ids}
self.apply_chat_template(messages, add_generation_prompt=add_generation_prompt, **self.tokenizer_kwargs) = {self.apply_chat_template(messages, add_generation_prompt=add_generation_prompt, **self.tokenizer_kwargs)}
''')
        # assert self.apply_chat_template(messages, add_generation_prompt=add_generation_prompt, **self.tokenizer_kwargs) == input_ids
        return messages

    @property
    def tokenizer_kwargs(self):
        return self.__dict__.get('tokenizer_kwargs', {})

    @tokenizer_kwargs.setter
    def tokenizer_kwargs(self, tokenizer_kwargs):
        self.__dict__['tokenizer_kwargs'] = tokenizer_kwargs

    def set_pad_token(self, verbose=True, vocab_size=None):
        if (pad_token_id := self.pad_token_id) in (None, eos_token_id := self.eos_token_id, bos_token_id := self.bos_token_id):
            valid_ids = self.encode(self.bos_boS_Sp_eoS_bou_up_eou_boa_BOC_boC_tc_eoC_boC_tc_eoC_EOC_eoa_boT_boR_tr_eoR_boR_tr_eoR_eoT)
            valid_ids = set(valid_ids) | {eos_token_id, bos_token_id, pad_token_id}
            [*items] = self.added_tokens_decoder.items()
            items.sort(key=lambda x: x[0], reverse=True)
            for token_id, token in items:
                if token_id in valid_ids:
                    continue
                pad_token = token.content
                pad_token_id = token_id
                break
            else:
                if not vocab_size:
                    with open(self.name_or_path + CONFIG_NAME, "r") as file:
                        vocab_size = json.load(file)['vocab_size']
                if len(self.vocab) < vocab_size:
                    pad_token = '[PAD]'
                    if pad_token not in self.vocab or pad_token == self.pad_token:
                        self.add_special_tokens({'pad_token': pad_token})
                    pad_token_id = self.vocab[pad_token]
                elif bos_token_id is not None:
                    # sacrifice bos_token_id for pad_token_id as the last resort
                    assert self.bos_token
                    pad_token = self.bos_token
                    pad_token_id == bos_token_id
                    self.bos_token_id = None
                    self.add_bos_token = False
                else:
                    raise ValueError("no available token for pad_token_id, please add_special_tokens({'pad_token': '[PAD]'}) manually!")
            self.pad_token = pad_token
            assert self.pad_token_id == pad_token_id
            if verbose:
                print(f"set pad_token = {pad_token} with id = {pad_token_id}")
        return self

    def rstrip(self, content, pad_token=None):
        if not pad_token:
            pad_token = self.pad_token
        pad_token_len = len(pad_token)
        # find the last index where suffix is NOT the pad token
        size = len(content)
        i = size
        while i >= pad_token_len and content[i - pad_token_len:i] == pad_token:
            i -= pad_token_len
        if i < size:
            content = content[:i]
        return content

    def readline(self, **kwargs):
        from patch.data import DataInstance
        if 'prompt' in kwargs and 'answer' in kwargs:
            yield from DataInstance.CausalLM(kwargs['prompt'], kwargs['answer'])(self)
        else:
            dictionary = kwargs.pop('dictionary', None)
            messages = kwargs['messages']
            pending_tool_calls = 0
            for message in messages:
                role = message.get('role')
                if role == 'assistant':
                    tool_calls = message.get('tool_calls') or []
                    pending_tool_calls += len(tool_calls)
                    if tool_calls:
                        assert kwargs.get('tools'), f'assistant tool_calls require non-empty tools schema (meta={kwargs['meta']})'
                        for tool_call in tool_calls:
                            if 'function' in tool_call:
                                tool_call = tool_call['function']
                            if dictionary and isinstance(tool_call['arguments'], str):
                                tool_call['arguments'] = json.loads(tool_call['arguments'])
                            elif dictionary is False and isinstance(tool_call['arguments'], dict):
                                tool_call['arguments'] = json_encode(tool_call['arguments'])
                elif role == 'tool':
                    if pending_tool_calls <= 0:
                        print(f"unexpected tool message: {message}, with meta = {kwargs['meta']}")
                        return
                    pending_tool_calls -= 1
            enable_thinking = kwargs.pop('enable_thinking', None)
            if not enable_thinking and messages[-1]['role'] == 'assistant':
                messages.append({'role': 'user', 'content': ''})
            yield from DataInstance.CausalLMDialog(**kwargs)(self)

    def load_data(self, path, dictionary=True, enable_thinking=False):
        with open(path, 'r') as file:
            for line in file:
                obj = json.loads(line)
                yield from self.readline(**obj, dictionary=dictionary, enable_thinking=enable_thinking)

    def load_data_parallel(self, path, dictionary=True, thinking=False, **kwargs):
        """
        Parallel version of load_data via std.batch_map.
        Use max_workers=... for multithreading, or processes=... for multiprocessing.
        Keeps input order and preserves the same preprocessing rules.
        """
        def process_line(line):
            obj = json.loads(line)
            if not obj.get('tools'):
                return []
            print(f"processing line with meta = {obj['meta']}")
            return [*self.readline(**obj)]

        with open(path, 'r', encoding='utf-8') as file:
            lines = file.readlines()

        if not kwargs:
            kwargs['max_workers'] = 8
        results = batch_map(process_line, lines, **kwargs)
        for result in results:
            if result is None:
                continue
            if isinstance(result, tuple) and result and result[0] == 'error':
                print(result[1])
                return
            yield from result

    def test_tokenizer(self, jsonl_path='../assets/data/chat/messages.jsonl'):
        report = {
            '__class__': self.__class__.__name__,
        }
        fields = (
            'begin_of_sequence',
            'end_of_document',
            'begin_of_reasoning',
            'end_of_reasoning',
            'begin_of_system',
            'end_of_system',
            'begin_of_user',
            'end_of_user',
            'begin_of_assistant',
            'end_of_assistant',
            'begin_of_tool_calls',
            'end_of_tool_calls',
            'begin_of_tool_call',
            'end_of_tool_call',
            'begin_of_name',
            'end_of_name',
            'begin_of_arguments',
            'end_of_arguments',
            'begin_of_key',
            'end_of_key',
            'begin_of_value',
            'end_of_value',
            'begin_of_tool',
            'end_of_tool',
            'begin_of_tool_response',
            'end_of_tool_response',
            'sep_between_tool_calls',
            'sep_between_tool_responses',
            'sep_between_arguments',
            'sep_between_key_value',
            'sep_after_arguments',
            'lstrip_system_content',
            'rstrip_system_content',
            'lstrip_user_content',
            'rstrip_user_content',
            'lstrip_assistant_content',
            'rstrip_assistant_content',
            'lstrip_tool_content',
            'rstrip_tool_content',
        )
        for field in fields:
            try:
                report[field] = getattr(self, field)
            except Exception as e:
                print(f"{field}: <ERROR: {type(e).__name__}: {e}>")
        print(json.dumps(report, ensure_ascii=False, indent=2))
        # for data in self.load_data(jsonl_path):
        for data in self.load_data_parallel(jsonl_path):
            ...
            # print(data.id)


def test_deepseek(model_path='../assets/deepseek-ai/DeepSeek-V3.2'):
    import importlib.util
    model_path = os.path.expanduser(model_path)
    encoding_dir = os.path.join(model_path, 'encoding')
    if not os.path.isdir(encoding_dir):
        raise FileNotFoundError(f'encoding dir not found: {encoding_dir}')
    encoding_file = os.path.join(encoding_dir, 'encoding_dsv32.py')
    spec = importlib.util.spec_from_file_location('encoding_dsv32', encoding_file)
    if spec is None or spec.loader is None:
        raise RuntimeError(f'failed to load deepseek encoding module from: {encoding_file}')
    dsv32 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(dsv32)

    tokenizer = AutoTokenizer.from_pretrained(model_path)
    def apply_chat_template(messages, **kwargs):
        kwargs.pop('add_generation_prompt', None)
        tokenize = kwargs.pop('tokenize', None)
        if tools := kwargs.pop('tools', None):
            if messages[0]['role'] != 'system':
                messages.insert(0, {'role': 'system'})
            messages[0]['tools'] = tools
        if 'thinking_mode' not in kwargs:
            kwargs['thinking_mode'] = "thinking"
        for message in messages:
            if message['role'] == 'assistant' and 'tool_calls' in message:
                tool_calls = message['tool_calls']
                for tool_call in tool_calls:
                    if 'function' not in tool_call:
                        tool_call['function'] = tool_call
                    function = tool_call['function']
                    if isinstance(function['arguments'], dict):
                        function['arguments'] = json_encode(function['arguments'])
        text = dsv32.encode_messages(messages, **kwargs)
        if tokenize:
            return tokenizer.encode(text)
        return text
    tokenizer.apply_chat_template = apply_chat_template
    tokenizer.extra_kwargs['thinking_mode'] = "thinking"
    tokenizer.extra_kwargs['drop_thinking'] = True
    tokenizer.extra_kwargs['add_default_bos_token'] = True
    del tokenizer.extra_kwargs['tokenize']
    tokenizer.set_pad_token()
    tokenizer.test_tokenizer()


def test_huggingface_models(model_path = '../assets/Qwen/Qwen3-8B'):
    model_path = os.path.expanduser(model_path)
    tokenizer = AutoTokenizer.from_pretrained(model_path)
    tokenizer.test_tokenizer()


if __name__ == '__main__':
    # bash run.sh patch.transformers.tokenization_utils_base.test_deepseek
    # bash run.sh patch.transformers.tokenization_utils_base.test_huggingface_models ../assets/Qwen/Qwen3.5-2B
    # bash run.sh patch.transformers.tokenization_utils_base.test_huggingface_models ../assets/Qwen/Qwen3.5-4B
    # bash run.sh patch.transformers.tokenization_utils_base.test_huggingface_models ../assets/google/gemma-3-3b --log=test_gemma-3-3b
    # PYTHONPATH=. python patch/transformers/tokenization_utils_base.py
    # test_huggingface_models()
    # test_huggingface_models('../assets/Qwen/Qwen3-8B/chatgpt_chat_template')
    # test_huggingface_models('../assets/google/gemma-3-12b-it')
    # test_huggingface_models('../assets/google/gemma-3-3b')
    # test_huggingface_models('../assets/Qwen/Qwen3.5-2B')
    test_huggingface_models('../assets/Qwen/Qwen2.5-0.5B-Instruct')
    # test_deepseek()