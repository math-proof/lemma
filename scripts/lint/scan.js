import { Lean } from '../../server/parser/lean.js';

export const publicSectionHeader = /^(?:@\[[^\]\n]*\]\s+)*public\s+(?:(?:noncomputable|meta)\s+)*section\b/;
export const preambleCommand = /^(?:(?:public|private|meta)\s+)*import\b|^(?:open|set_option|attribute)\b/;

/** File-level binder commands on a comment- and string-blanked line. */
export function binderCommand(line) {
    return /^(variables?|universe)(?=\s|$|[({\[⦃])/.exec(line)?.[1] ?? null;
}

/**
 * Shared scanning helpers for the lemma linter (`./index.js`).
 *
 * The lean.js parse tree (`server/parser/lean.js`) stamps a 1-based `line` on every node but carries no columns,
 * so the text rules work on the source text with comments and string literals blanked out (line / column preserved)
 * plus a bracket-aware scanner; that is enough for the layout rules and the token-level tactic rules.
 */

/**
 * `source` with comments (`-- …`, nested `/- … -/`, doc-strings `/-- … -/`) and string literals blanked out;
 * newlines are kept, so line numbers and columns are unchanged.
 * @param {string} source
 */
export function blankLeanComments(source, docstrings) {
    const s = String(source ?? '');
    let out = '';
    let depth = 0;
    let docStart = -1;
    let inString = false;
    for (let i = 0; i < s.length; i++) {
        const c = s[i];
        const d = s[i + 1];
        const blank = (ch) => (ch === '\n' ? '\n' : ' ');
        if (depth > 0) {
            if (c === '/' && d === '-') { depth++; out += '  '; i++; continue; }
            if (c === '-' && d === '/') {
                depth--;
                if (depth === 0 && docStart !== -1) {
                    docstrings.push({ start: docStart, end: i });
                    docStart = -1;
                }
                out += '  '; i++; continue;
            }
            out += blank(c);
            continue;
        }
        if (inString) {
            if (c === '\\' && d != null) { out += blank(c) + blank(d); i++; continue; }
            if (c === '"') inString = false;
            out += blank(c);
            continue;
        }
        if (c === '/' && d === '-') {
            if (docstrings && /[-!]/.test(s[i + 2] ?? '')) docStart = i + 3;
            depth = 1; out += '  '; i++; continue;
        }
        if (c === '-' && d === '-') {
            while (i < s.length && s[i] !== '\n') { out += ' '; i++; }
            if (i < s.length) out += '\n';
            continue;
        }
        if (c === "'" && d === '"' && s[i + 2] === "'") { out += '   '; i += 2; continue; } // char literal '"'
        if (c === '"') { inString = true; out += ' '; continue; }
        out += c;
    }
    return out;
}

const OPEN = { '(': ')', '[': ']', '{': '}', '⟨': '⟩', '⦃': '⦄', '⁅': '⁆' };
const CLOSE = { ')': '(', ']': '[', '}': '{', '⟩': '⟨', '⦄': '⦃', '⁆': '⁅' };
const IDENT_CHAR = /[\p{L}\p{N}_'!?.₀-₉ₐ-ₜ]/u;

/** identifier-ish character (Lean names: letters, digits, `_`, `'`, `!`, `?`, subscripts) */
export const isIdentChar = (ch) => ch != null && IDENT_CHAR.test(ch);

/** Find the first proposition after an expression has ended the proposition run. */
export function splitGivenProposition(binders, classify) {
    let seenProposition = false;
    let endedPropositionRun = false;
    for (const binder of binders) {
        const kind = classify(binder);
        if (kind === 'prop') {
            if (endedPropositionRun) return binder;
            seenProposition = true;
        } else if (kind === 'expr' && seenProposition) {
            endedPropositionRun = true;
        }
    }
    return null;
}

export const givenPropositionRunMessage =
    'keep propositions under `-- given` in a single consecutive run';

/**
 * Prepared view of a Lean file.
 * @param {string} source
 */
export function prepare(source) {
    const src = String(source ?? '');
    const raw = src.split(/\r?\n/);
    const code = blankLeanComments(src).split(/\r?\n/);
    const indent = [];
    const unicodeTypeNotations = [];
    const notation = /ℝ≥0∞?|ℚ≥0|ℕ\+/y;

    // bracket structure over the whole file: for every line, the stack of open brackets at its start,
    // and for every open bracket its matching close position
    const stackAtLineStart = [];
    const pairs = new Map(); // `${line}:${col}` of an opener -> { line, col } of its closer
    const stack = [];
    for (let i = 0; i < code.length; i++) {
        stackAtLineStart.push(stack.map((e) => e.ch));
        // char literals of brackets, e.g. `'('`, must not count as brackets
        const l = code[i] = code[i].replace(/(^|[^\p{L}\p{N}_'.\]])'([()[\]{}⟨⟩])'/gu, (_, p) => `${p}   `);
        const trimmed = l.trimStart();
        indent.push(trimmed ? l.length - trimmed.length : -1);
        for (let j = 0; j < l.length; j++) {
            const ch = l[j];
            if (ch === 'ℝ' || ch === 'ℚ' || ch === 'ℕ') {
                notation.lastIndex = j;
                const match = notation.exec(l);
                if (match) unicodeTypeNotations.push({ line: i + 1, col: j + 1, text: match[0] });
            }
            if (OPEN[ch]) stack.push({ ch, line: i, col: j });
            else if (CLOSE[ch]) {
                // tolerate mismatches: pop up to the matching opener if any
                let k = stack.length - 1;
                while (k >= 0 && stack[k].ch !== CLOSE[ch]) k--;
                if (k < 0) continue;
                const o = stack[k];
                stack.length = k;
                pairs.set(`${o.line}:${o.col}`, { line: i, col: j });
            }
        }
    }
    return { raw, code, indent, stackAtLineStart, pairs, unicodeTypeNotations };
}

/** matching closer of the opener at (line, col), or null */
export function closerOf(P, line, col) {
    return P.pairs.get(`${line}:${col}`) ?? null;
}

/**
 * Walk the characters of `text` keeping the bracket depth; `fn(ch, j, depth, stackTop)` returns true to stop.
 * The depth is the depth *before* `ch` is applied when `ch` is an opener, after when it is a closer.
 */
export function walk(text, fn, initial = []) {
    const st = [...initial];
    for (let j = 0; j < text.length; j++) {
        const ch = text[j];
        if (CLOSE[ch] && st.length && st[st.length - 1] === CLOSE[ch]) st.pop();
        if (fn(ch, j, st.length, st[st.length - 1]) === true) return j;
        if (OPEN[ch]) st.push(ch);
    }
    return -1;
}

/** split `text` at top-level (depth 0) occurrences of `sep` (a string) */
export function splitTop(text, sep) {
    const parts = [];
    let last = 0;
    walk(text, (ch, j, depth) => {
        if (depth === 0 && text.startsWith(sep, j)) {
            parts.push(text.slice(last, j));
            last = j + sep.length;
        }
    });
    parts.push(text.slice(last));
    return parts;
}

/** index of the first top-level occurrence of a regex-tested token in `text` (or -1) */
export function findTop(text, test) {
    return walk(text, (ch, j, depth) => depth === 0 && test(text, j));
}

/** words (identifiers) in a code string */
export function words(text) {
    return text.match(/[\p{L}_][\p{L}\p{N}_'!?₀-₉ₐ-ₜ]*/gu) ?? [];
}

/** whole-word occurrence test for a Lean identifier (dots count as separators on the left only) */
export function hasWord(text, name) {
    if (!name) return false;
    let from = 0;
    for (;;) {
        const k = text.indexOf(name, from);
        if (k < 0) return false;
        const before = text[k - 1];
        const after = text[k + name.length];
        if (!(before && /[\p{L}\p{N}_'!?₀-₉ₐ-ₜ.]/u.test(before)) && !(after && /[\p{L}\p{N}_'!?₀-₉ₐ-ₜ]/u.test(after))) return true;
        from = k + 1;
    }
}

/**
 * True when `identIndex` sits in an intro / fun / pattern binder list, not a later use on the same line.
 * After `fun x =>` / `λ x ↦`, later identifiers are uses (`fun k => f h₀.1`, `fun y => g hdiff`).
 */
export function isBinderKeywordContext(line, identIndex) {
    const before = String(line ?? '').slice(0, identIndex);
    const m = before.match(/(^|[^\p{L}\p{N}_'])((intro|rintro|fun|obtain|rcases|cases|induction|with)\b|[λ∑∏∫∀∃⨆⨅])([^,;]*)$/u);
    if (!m) return false;
    const kw = m[2];
    const rest = m[4];
    if (kw === 'fun' || kw === 'λ') {
        // binders last until the arrow
        return !/=>|↦/.test(rest);
    }
    // `intro h (` / `with ⟨` starts a following argument, not a binder name
    if (/[[(]\s*$/.test(rest)) return false;
    return true;
}

/** count of whole-word occurrences */
export function countWord(text, name) {
    let n = 0;
    let from = 0;
    for (;;) {
        const k = text.indexOf(name, from);
        if (k < 0) return n;
        const before = text[k - 1];
        const after = text[k + name.length];
        if (!(before && /[\p{L}\p{N}_'!?₀-₉ₐ-ₜ.]/u.test(before)) && !(after && /[\p{L}\p{N}_'!?₀-₉ₐ-ₜ]/u.test(after))) n++;
        from = k + 1;
    }
}

const DECL_RE = /^((?:@\[[^\]]*\]\s*)?)((?:(?:private|public|protected|noncomputable|unsafe|partial|nonrec)\s+)*)(lemma|theorem|def|abbrev|instance|example|structure|class|inductive|opaque|axiom)\b\s*([^\s:({[⦃]*)/;
const MARKER_RE = /^\s*--\s*(given|imply|proof)\s*$/;

/**
 * Top-level declarations: { kind, name, attrs, attrLine, line (0-based decl line), end (exclusive), markers }.
 * A declaration runs until the next line with code at column 0.
 */
export function findDecls(P) {
    const { code, raw } = P;
    const decls = [];
    for (let i = 0; i < code.length; i++) {
        const m = DECL_RE.exec(code[i]);
        if (!m) continue;
        let attrs = m[1] ? m[1].trim() : '';
        let attrLine = m[1] ? i : -1;
        if (!attrs) {
            // `@[…]` on the line(s) above; a list may span multiple lines.
            let k = i - 1;
            while (k >= 0 && (/^\s*$/.test(code[k]) || /^\s+/.test(code[k])) && !/^\s*@\[/.test(code[k])) k--;
            if (k >= 0 && /^\s*@\[/.test(code[k])) {
                let text = code[k].trim();
                let line = k;
                while (!/\]\s*$/.test(text) && line + 1 < i) text += ' ' + code[++line].trim();
                if (/\]\s*$/.test(text)) { attrs = text; attrLine = k; }
            }
        }
        let end = i + 1;
        while (end < code.length && !/^\S/.test(code[end])) end++;
        // trailing blank lines do not belong to the declaration
        let last = end;
        while (last > i + 1 && /^\s*$/.test(code[last - 1])) last--;
        const markers = {};
        for (let k = i + 1; k < last; k++) {
            const mm = MARKER_RE.exec(raw[k]);
            if (mm && markers[mm[1]] == null) markers[mm[1]] = k;
        }
        decls.push({ kind: m[3], name: m[4], attrs, attrLine, line: i, end: last, markers });
        i = end - 1;
    }
    return decls;
}

/**
 * Signature of a lemma / theorem: binder groups up to the conclusion colon, the conclusion colon and the `:=`.
 * Positions are { line, col } (0-based).
 *
 * When `P.tree` is the lean.js parse, binder groups, the conclusion colon, and `:=` come from that
 * tree. `prepare` has already paired every bracket, so each binder's text is the source slice between
 * its opener and that closer. The character walk remains for a missing tree and for shapes the tree
 * does not represent (`⦃…⦄`, `.{…}`, pattern clauses).
 */
export function parseSignature(P, decl) {
    if (decl.sig) return decl.sig;
    if (P.tree) {
        const fromTree = signatureFromTree(P, decl);
        if (fromTree) return fromTree;
    }
    return parseSignatureText(P, decl);
}

const BINDER_OPEN = { LeanParenthesis: '(', LeanBrace: '{', LeanBracket: '[' };
const BINDER_CONTAINERS = new Set([
    'LeanArgsSpaceSeparated', 'LeanArgsIndented', 'LeanArgsNewLineSeparated', 'LeanArgsCommaSeparated',
]);

function* walkNodes(node, seen = new Set()) {
    if (!node || typeof node !== 'object' || seen.has(node)) return;
    seen.add(node);
    yield node;
    if (Array.isArray(node.args)) for (const c of node.args) yield* walkNodes(c, seen);
    if (node.lhs) yield* walkNodes(node.lhs, seen);
    if (node.rhs) yield* walkNodes(node.rhs, seen);
    if (node.arg) yield* walkNodes(node.arg, seen);
}

/** Keyword line (0-based) → declaration node. Built once per prepared file. */
function declAstIndex(P) {
    if (P.declAst) return P.declAst;
    const { LeanDef } = Lean.classes;
    const map = new Map();
    for (const n of walkNodes(P.tree)) {
        if (!(n instanceof LeanDef)) continue;
        const line = (n._birthLine ?? 0) - 1;
        if (line >= 0 && !map.has(line)) map.set(line, n);
    }
    P.declAst = map;
    return map;
}

/** First depth-0 index on `line` where `test(lineText, j)` holds, at or after `fromCol`. */
function findOnLine(P, line, fromCol, test) {
    const l = P.code[line] ?? '';
    let found = -1;
    walk(l, (ch, j, depth) => {
        if (j < fromCol || depth !== 0) return;
        if (test(l, j)) { found = j; return true; }
    }, P.stackAtLineStart[line] ?? []);
    return found;
}

function collectBinderNodes(root, out) {
    if (!root) return;
    const name = root.constructor?.name;
    if (BINDER_OPEN[name]) { out.push(root); return; }
    if (!BINDER_CONTAINERS.has(name)) return;
    for (const c of root.args || []) collectBinderNodes(c, out);
}

/**
 * Interior of a bracket group, matching the character walk: every line before the closer
 * keeps its trailing newline, and the closer itself is not included.
 */
function binderInterior(P, openLine, openCol, closeLine, closeCol) {
    if (openLine === closeLine) return (P.code[openLine] ?? '').slice(openCol + 1, closeCol);
    let text = (P.code[openLine] ?? '').slice(openCol + 1) + '\n';
    for (let i = openLine + 1; i < closeLine; i++) text += (P.code[i] ?? '') + '\n';
    text += (P.code[closeLine] ?? '').slice(0, closeCol);
    return text;
}

function signatureFromTree(P, decl) {
    const node = declAstIndex(P).get(decl.line);
    if (!node) return null;
    const assignNode = node.assignment;
    if (assignNode?.constructor?.name !== 'LeanAssign' || typeof assignNode._birthLine !== 'number') return null;
    const header = assignNode.lhs;
    if (!header) return null;
    const colonNode = header.constructor?.name === 'LeanColon' ? header : null;
    const assignLine = assignNode._birthLine - 1;
    if (assignLine < decl.line || assignLine >= P.code.length) return null;
    const sigEnd = Math.max(assignLine, decl.markers?.proof ?? assignLine);
    // Strict implicits and universe binders are not binder nodes in this tree.
    for (let i = decl.line; i <= sigEnd && i < P.code.length; i++) {
        const l = P.code[i];
        if (l.includes('⦃') || l.includes('.{') || /^\s*\|/.test(l)) return null;
    }
    let colon = null;
    if (colonNode) {
        if (typeof colonNode._birthLine !== 'number') return null;
        const colonLine = colonNode._birthLine - 1;
        const col = findOnLine(P, colonLine, colonLine === decl.line ? startColOf(P, decl) : 0,
            (l, j) => l[j] === ':' && l[j + 1] !== '=');
        if (col < 0) return null;
        colon = { line: colonLine, col };
    }
    // With `-- proof`, the text walk keeps the last top-level `:=` before that marker
    // (a nested `have`/`let` can sit between `:= by` and the marker). Without the marker,
    // the declaration `:=` is the assign node itself.
    let assign;
    if (decl.markers?.proof != null && colon) {
        assign = lastAssignBefore(P, colon.line, decl.markers.proof, colon.col + 1);
    } else {
        const col = findOnLine(P, assignLine, colon && colon.line === assignLine ? colon.col + 1 : (assignLine === decl.line ? startColOf(P, decl) : 0),
            (l, j) => l[j] === ':' && l[j + 1] === '=');
        if (col >= 0) assign = { line: assignLine, col };
    }
    if (!assign) return null;

    const binders = [];
    collectBinderNodes(colonNode ? colonNode.lhs : header, binders);
    const groups = [];
    const from = new Map();
    // `@[simp] theorem name` sits before the name. A bracket there is an attribute, not a binder.
    const head = DECL_RE.exec(P.code[decl.line] ?? '');
    const startCol = head ? head[0].length : 0;
    for (const b of binders) {
        const open = BINDER_OPEN[b.constructor.name];
        const line = (b._birthLine ?? b.line ?? 0) - 1;
        if (!open || line < decl.line || line > assign.line) return null;
        let col = findOnLine(P, line, from.get(line) ?? 0, (l, j) => l[j] === open);
        if (line === decl.line && col >= 0 && col < startCol) {
            const attrClose = closerOf(P, line, col);
            if (!attrClose) return null;
            const interior = binderInterior(P, line, col, attrClose.line, attrClose.col).replace(/\s+/g, '');
            const reprint = String(b).replace(/\s+/g, '');
            from.set(line, attrClose.col + 1);
            // This node is the attribute itself. A later binder node must not consume it.
            if (reprint === interior || reprint === `${open}${interior}${CLOSE[open]}`) continue;
            col = findOnLine(P, line, attrClose.col + 1, (l, j) => l[j] === open);
        }
        if (col < 0) return null;
        const close = closerOf(P, line, col);
        if (!close) return null;
        const g = { open, line, col, endLine: close.line, endCol: close.col, text: binderInterior(P, line, col, close.line, close.col) };
        Object.assign(g, parseBinder(g));
        groups.push(g);
        from.set(close.line, Math.max(from.get(close.line) ?? 0, close.col + 1));
    }
    if (groups.length === 0 && signatureHasBinder(P, decl, colon ? colon.line : assign.line)) return null;
    // No conclusion colon: the text walk treats every depth-0 bracket before `:=` as a binder,
    // including parentheses of the conclusion itself. Fall back when those counts differ.
    if (!colon && depth0Openers(P, decl, assign) !== groups.length) return null;
    return { groups, colon, assign };
}

/** Depth-0 `(` / `{` / `[` from the declaration name through the character before `assign`. */
function depth0Openers(P, decl, assign) {
    const startCol = startColOf(P, decl);
    let n = 0;
    for (let i = decl.line; i <= assign.line && i < P.code.length; i++) {
        const from = i === decl.line ? startCol : 0;
        const until = i === assign.line ? assign.col : (P.code[i]?.length ?? 0);
        walk(P.code[i] ?? '', (ch, j, depth) => {
            if (j >= until) return true;
            if (j >= from && depth === 0 && (ch === '(' || ch === '{' || ch === '[')) n++;
        }, P.stackAtLineStart[i] ?? []);
    }
    return n;
}

function startColOf(P, decl) {
    const head = DECL_RE.exec(P.code[decl.line] ?? '');
    return head ? head[0].length : 0;
}

/** Last depth-0 `:=` on lines `fromLine .. toLine` (toLine exclusive), starting at `fromCol` on the first line. */
function lastAssignBefore(P, fromLine, toLine, fromCol) {
    let found = null;
    for (let i = fromLine; i < toLine && i < P.code.length; i++) {
        const col = findOnLine(P, i, i === fromLine ? fromCol : 0, (l, j) => l[j] === ':' && l[j + 1] === '=');
        if (col >= 0) found = { line: i, col };
    }
    return found;
}

/** A `(…)` / `{…}` / `[…]` after the declaration name and at or before `endLine`. */
function signatureHasBinder(P, decl, endLine) {
    const startCol = startColOf(P, decl);
    for (let i = decl.line; i <= endLine && i < P.code.length; i++) {
        const from = i === decl.line ? startCol : 0;
        if (findOnLine(P, i, from, (l, j) => l[j] === '(' || l[j] === '{' || l[j] === '[') >= 0) return true;
    }
    return false;
}

function parseSignatureText(P, decl) {
    const { code } = P;
    const groups = [];
    let colon = null;
    const cands = []; // top-level `:=` (after the binders), with the number of have/let-like keywords before each
    let keywords = 0;
    const st = [];
    let cur = null;
    const m = DECL_RE.exec(code[decl.line]);
    const startCol = m ? m[0].length : 0;
    outer: for (let i = decl.line; i < decl.end; i++) {
        const l = code[i];
        for (let j = i === decl.line ? startCol : 0; j < l.length; j++) {
            const ch = l[j];
            if (st.length === 0) {
                if (colon && /[a-zA-Z]/.test(ch) && !/[\p{L}\p{N}_'.]/u.test(l[j - 1] ?? ' ')) {
                    const w = /^(have|haveI|let|letI|obtain|set|generalize)(?![\p{L}\p{N}_'])/u.exec(l.slice(j));
                    if (w) keywords++;
                }
                if (OPEN[ch]) {
                    cur = colon ? null : { open: ch, line: i, col: j, text: '' };
                    st.push(ch);
                    continue;
                }
                if (ch === ':' && l[j + 1] === '=') {
                    cands.push({ line: i, col: j, keywords });
                    if (!colon) break outer;
                    j++;
                    continue;
                }
                if (ch === ':' && !colon) colon = { line: i, col: j };
                if (ch === '|' && !colon) break outer; // pattern-matching definition
                continue;
            }
            if (CLOSE[ch] && st[st.length - 1] === CLOSE[ch]) {
                st.pop();
                if (st.length === 0 && cur) {
                    cur.endLine = i;
                    cur.endCol = j;
                    groups.push(cur);
                    cur = null;
                    continue;
                }
            } else if (OPEN[ch]) st.push(ch);
            if (cur) cur.text += ch;
        }
        if (cur) cur.text += '\n';
    }
    let assign = null;
    if (!colon) assign = cands[0] ?? null;
    else if (decl.markers.proof != null) {
        const before = cands.filter((c) => c.line < decl.markers.proof);
        assign = before[before.length - 1] ?? cands[0] ?? null;
    } else {
        // the first `:=` not consumed by a `have` / `let` / … inside the conclusion
        assign = cands.find((c, k) => c.keywords <= k) ?? cands[0] ?? null;
    }
    if (assign) assign = { line: assign.line, col: assign.col };
    for (const g of groups) Object.assign(g, parseBinder(g));
    return { groups, colon, assign };
}

/** `{a b : T := v}` → { kind, names, type, deflt } */
export function parseBinder(g) {
    let open = g.open;
    let text = g.text;
    if (open === '{' && text.startsWith('{') && text.endsWith('}')) { open = '⦃'; text = text.slice(1, -1); }
    const kind = { '(': 'explicit', '{': 'implicit', '[': 'instImplicit', '⦃': 'strictImplicit' }[open] ?? 'other';
    const flat = text.replace(/\s+/g, ' ').trim();
    const k = findTop(flat, (t, j) => t[j] === ':' && t[j + 1] !== '=');
    const a = findTop(flat, (t, j) => t[j] === ':' && t[j + 1] === '=');
    let names = [];
    let type = flat;
    let deflt = null;
    if (k >= 0 && (a < 0 || k < a)) {
        names = flat.slice(0, k).trim().split(/\s+/).filter(Boolean);
        type = (a >= 0 ? flat.slice(k + 1, a) : flat.slice(k + 1)).trim();
        if (a >= 0) deflt = flat.slice(a + 2).trim();
        if (names.some((n) => !/^[\p{L}_][\p{L}\p{N}_'!?₀-₉ₐ-ₜ.]*$/u.test(n))) { names = []; type = flat; deflt = null; }
    }
    return { kind, names, type, deflt, flat };
}
