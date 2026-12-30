/**
 * Convert a LaTeX CST from `latex.js` into the search fingerprint tree that
 * Lean `toJSON({ leaves, binders })` produces.
 *
 * Shape:
 *   - nodes: `{ Head: [children] }`
 *   - leaves: `"$n"` (free name, numbered by first appearance), `"?n"`
 *     (De Bruijn, `?0` nearest), numerals, or `""` (dropped)
 *
 * Presentation from the lemma printer (`\color`, `\colorbox`, `\mathord`,
 * `\tag`, spacing commands, and the `{…}` wrappers around atoms) is omitted.
 */
import { LatexParser } from './latex.js';

const SPACES = new Set([
    '\\ ', '\\:', '\\,', '\\;', '\\!', '\\enspace', '\\thinspace',
    '\\negthinspace', '\\quad', '\\qquad', '\\displaystyle',
]);

const GREEK = {
    '\\alpha': 'α', '\\beta': 'β', '\\gamma': 'γ', '\\delta': 'δ',
    '\\epsilon': 'ε', '\\zeta': 'ζ', '\\eta': 'η', '\\theta': 'θ',
    '\\iota': 'ι', '\\kappa': 'κ', '\\lambda': 'λ', '\\mu': 'μ',
    '\\nu': 'ν', '\\xi': 'ξ', '\\pi': 'π', '\\rho': 'ρ', '\\sigma': 'σ',
    '\\tau': 'τ', '\\upsilon': 'υ', '\\phi': 'φ', '\\chi': 'χ',
    '\\psi': 'ψ', '\\omega': 'ω',
    '\\Gamma': 'Γ', '\\Delta': 'Δ', '\\Theta': 'Θ', '\\Lambda': 'Λ',
    '\\Xi': 'Ξ', '\\Pi': 'Π', '\\Sigma': 'Σ', '\\Phi': 'Φ', '\\Psi': 'Ψ',
    '\\Omega': 'Ω',
};

const CONSTANT_HEADS = new Map([
    ['ℕ', 'Nat'], ['\\mathbb{N}', 'Nat'],
    ['ℤ', 'Int'],
    ['ℚ', 'Rat'],
    ['ℂ', 'Complex'],
    ['ℝ', 'Real'], ['\\mathbb{R}', 'Real'],
    ['π', 'Pi'],
    ['∞', 'Infty'], ['\\infty', 'Infty'],
    ['𝟙', 'One'],
]);

const INFIX_HEAD = {
    '+': 'Add', '＋': 'Add', '\\pm': 'Add',
    '-': 'Sub', '−': 'Sub',
    '*': 'Mul', '\\cdot': 'Mul', '\\times': 'Mul', '×': 'Mul',
    '/': 'Div', '\\div': 'Div', '÷': 'Div',
    '=': 'Eq',
    '\\ne': 'Ne', '\\neq': 'Ne', '≠': 'Ne',
    '<': 'Lt', '\\lt': 'Lt',
    '>': 'Gt', '\\gt': 'Gt',
    '\\le': 'Le', '\\leq': 'Le', '≤': 'Le',
    '\\ge': 'Ge', '\\geq': 'Ge', '≥': 'Ge',
    '\\in': 'In', '∈': 'In',
    '\\notin': 'Notin',
    '\\subset': 'Subset', '\\subseteq': 'Subset',
    '\\supset': 'Supset', '\\supseteq': 'Supset',
    '\\sim': 'Distributed', '∼': 'Distributed',
    '\\perp': 'Indep', '⟂': 'Indep',
    '\\approx': 'Approx', '≈': 'Approx',
    '\\equiv': 'Equiv',
    '\\to': 'Function', '\\rightarrow': 'Function',
    '\\implies': 'Imp', '\\Rightarrow': 'Imp',
    '\\iff': 'Iff', '\\leftrightarrow': 'Iff',
    '\\land': 'And', '\\wedge': 'And',
    '\\lor': 'Or', '\\vee': 'Or',
    '|': 'Cond',
    ':': 'Colon',
    '\\cup': 'Union', '\\cap': 'Inter',
    '\\setminus': 'SDiff',
    '\\circ': 'Comp',
    '^': 'Pow',
};

const BIG_HEAD = {
    '\\sum': 'Sum', '\\prod': 'Prod', '\\coprod': 'Coprod',
    '\\int': 'Integral', '∫': 'Integral', '\\oint': 'Integral',
    '\\iint': 'Integral', '\\iiint': 'Integral',
    '∬': 'Integral', '∭': 'Integral',
    '\\bigcap': 'Bigcap', '\\bigcup': 'Bigcup',
    '\\min': 'Min', '\\max': 'Max', '\\inf': 'Inf', '\\sup': 'Sup',
    '\\lim': 'Lim', '\\limsup': 'Limsup', '\\liminf': 'Liminf',
    '⨅': 'Inf', '⨆': 'Sup',
};

const QUANT_HEAD = {
    '\\forall': 'All', '∀': 'All',
    '\\exists': 'Any', '∃': 'Any',
    '\\nexists': 'Any', '∄': 'Any',
};

const DROP_COMMANDS = new Set([
    '\\mathord', '\\mathrel', '\\mathbin', '\\mathop',
    '\\left', '\\right', '\\bigl', '\\bigr', '\\Bigl', '\\Bigr',
    '\\biggl', '\\biggr', '\\Biggl', '\\Biggr',
    '\\big', '\\Big', '\\bigg', '\\Bigg',
    '\\limits', '\\nolimits',
]);

const VARIABLE_TAIL = /[\u2080-\u2089\u2090-\u209C\u1D62-\u1D6A\u2C7C']+$/u;

function isMathVariable(text) {
    const raw = String(text ?? '');
    const base = raw.replace(VARIABLE_TAIL, '');
    if ([...base].length === 1 && /\p{L}/u.test(base)) return true;
    return /^\p{L}_\S+$/u.test(raw);
}

function capHead(name) {
    const raw = String(name ?? '');
    if (!raw) return '';
    return raw.charAt(0).toUpperCase() + raw.slice(1);
}

function className(node) {
    return node?.constructor?.name ?? '';
}

function isNode(node, name) {
    return className(node) === name;
}

function kids(node) {
    return Array.isArray(node?.args) ? node.args : [];
}

function isSpace(node) {
    if (!node) return true;
    if (isNode(node, 'LatexCaret')) return true;
    if (isNode(node, 'LatexCommand') && SPACES.has(node.text)) return true;
    if (isNode(node, 'LatexText') && (!node.text || node.text === '~')) return true;
    return false;
}

function isInverseExponent(node) {
    const cur = unwrapPresentation(node) ?? node;
    if (!isNode(cur, 'LatexUnaryOperator')) return false;
    const sign = cur.operator?.text;
    if (sign !== '-' && sign !== '−' && sign !== '－') return false;
    const arg = unwrapPresentation(cur.arg) ?? cur.arg;
    const text = (isNode(arg, 'LatexNumber') || isNode(arg, 'LatexText')) ? arg.text : plainText(arg);
    return text === '1';
}

function plainText(node) {
    if (!node) return '';
    if (isNode(node, 'LatexText') || isNode(node, 'LatexNumber') || isNode(node, 'LatexCommand'))
        return node.text ?? '';
    if (isNode(node, 'LatexBrace') || isNode(node, 'LatexUnary'))
        return plainText(node.arg ?? kids(node)[0]);
    if (isNode(node, 'LatexArgsNullSeparated') || isNode(node, 'LatexArgsSpaceSeparated')) {
        const parts = kids(node).filter((arg) => !isSpace(arg));
        if (parts.length === 1) return plainText(parts[0]);
        return parts.map(plainText).join('');
    }
    return '';
}

/** `d_{x}` / `d_x` as one identifier, or null when this is not a name. */
function identifierOf(node) {
    if (!node || isSpace(node)) return null;
    if (isNode(node, 'LatexNumber')) return node.text;
    if (isNode(node, 'LatexText')) {
        const text = node.text ?? '';
        if (GREEK[text]) return GREEK[text];
        if (/^[\p{L}_][\p{L}\p{N}_]*$/u.test(text) || text === '∞' || text === '𝟙') return text;
        return null;
    }
    if (isNode(node, 'LatexCommand')) {
        if (GREEK[node.text]) return GREEK[node.text];
        if (node.text === '\\infty') return '∞';
        return null;
    }
    if (isNode(node, 'LatexBrace'))
        return identifierOf(node.arg ?? kids(node)[0]);
    if (isNode(node, 'LatexInfix') && node.operator?.text === '_') {
        const base = identifierOf(node.left);
        const sub = identifierOf(node.right) ?? plainText(node.right);
        if (base && sub) return `${base}_${sub}`;
        return null;
    }
    if (isNode(node, 'LatexArgsNullSeparated') || isNode(node, 'LatexArgsSpaceSeparated') || isNode(node, 'LatexUnaryFunction')) {
        const parts = kids(node).filter((arg) => !isSpace(arg) && !isNode(arg, 'LatexCommand'));
        if (isNode(node, 'LatexUnaryFunction')) {
            const op = node.operator?.text;
            if (op === '\\mathrm' || op === '\\mathbf' || op === '\\mathit' || op === '\\mathsf' || op === '\\mathtt' || op === '\\mathcal')
                return identifierOf(node.arg);
        }
        if (parts.length === 1) return identifierOf(parts[0]);
    }
    return null;
}

function leaf(name, ctx) {
    const text = String(name ?? '');
    if (!text) return '';
    const constant = CONSTANT_HEADS.get(text);
    if (constant) return { [constant]: [] };
    if (/^\d+$/.test(text)) return text;
    for (let i = ctx.binders.length - 1; i >= 0; i--) {
        if (ctx.binders[i] === text) return `?${ctx.binders.length - 1 - i}`;
    }
    if (!isMathVariable(text) && /^[\p{L}_][\p{L}\p{N}_]*$/u.test(text) && !text.startsWith('_'))
        return { [capHead(text)]: [] };
    if (!ctx.leaves.has(text)) ctx.leaves.set(text, ctx.leaves.size + 1);
    return `$${ctx.leaves.get(text)}`;
}

function dropEmpty(value) {
    return value !== '' && value != null;
}

function asArray(value) {
    if (value == null || value === '') return [];
    return Array.isArray(value) ? value.filter(dropEmpty) : [value];
}

function headOfJson(value) {
    if (!value || typeof value !== 'object' || Array.isArray(value)) return null;
    const keys = Object.keys(value);
    return keys.length === 1 ? keys[0] : null;
}

/** Operator text, including a trailing subscript such as `\perp_{i}`. */
function operatorInfo(node) {
    if (!node) return null;
    if (isNode(node, 'LatexCommand') || isNode(node, 'LatexText'))
        return { op: node.text, script: null };
    if (isNode(node, 'LatexInfix') && node.operator?.text === '_') {
        const base = operatorInfo(node.left);
        if (base) return { op: base.op, script: node.right };
    }
    return null;
}

function unwrapPresentation(node) {
    let cur = node;
    for (let n = 0; n < 8 && cur; n++) {
        if (isNode(cur, 'LatexDocument') && kids(cur).length === 1) {
            cur = kids(cur)[0];
            continue;
        }
        if (isNode(cur, 'LatexTag')) {
            cur = cur.equation ?? kids(cur)[0];
            continue;
        }
        if (isNode(cur, 'LatexBrace')) {
            cur = cur.arg ?? kids(cur)[0];
            continue;
        }
        if (isNode(cur, 'LatexBinary')) {
            const op = kids(cur)[0]?.text;
            if (op === '\\color' || op === '\\textcolor') {
                cur = kids(cur)[kids(cur).length - 1];
                continue;
            }
        }
        if (isNode(cur, 'LatexUnaryFunction')) {
            const op = cur.operator?.text;
            if (op === '\\mathord' || op === '\\mathrel' || op === '\\mathbin' || op === '\\phantom' || op === '\\text' || op === '\\textbf') {
                cur = cur.arg;
                continue;
            }
        }
        if ((isNode(cur, 'LatexArgsNullSeparated') || isNode(cur, 'LatexArgsSpaceSeparated')) && kids(cur).filter((arg) => !isSpace(arg)).length === 1) {
            cur = kids(cur).find((arg) => !isSpace(arg));
            continue;
        }
        break;
    }
    return cur;
}

function sizingDelims(node) {
    if (!isNode(node, 'LatexSizingGroup') && !isNode(node, 'LatexParenthesisGroup') && !isNode(node, 'LatexBracketGroup'))
        return null;
    const left = plainText(kids(node)[0]) + plainText(kids(kids(node)[0])[1]);
    const rightNode = kids(node)[kids(node).length - 1];
    const right = plainText(rightNode) + plainText(kids(rightNode)[1]);
    const body = kids(node).slice(1, -1).filter((arg) => !isSpace(arg));
    return { left, right, body, node };
}

function intervalHead(left, right) {
    const l = left.replace(/\\left|\\right/g, '');
    const r = right.replace(/\\left|\\right/g, '');
    if ((l === '[' || l.endsWith('[')) && (r === ']' || r.endsWith(']'))) return 'Icc';
    if ((l === '[' || l.endsWith('[')) && (r === ')' || r.endsWith(')'))) return 'Ico';
    if ((l === '(' || l.endsWith('(')) && (r === ']' || r.endsWith(']'))) return 'Ioc';
    if ((l === '(' || l.endsWith('(')) && (r === ')' || r.endsWith(')'))) return 'Ioo';
    return null;
}

function splitComma(nodes) {
    const parts = [];
    let cur = [];
    for (const node of nodes) {
        if (isNode(node, 'LatexText') && node.text === '$')
            continue;
        if (isNode(node, 'LatexText') && node.text === ',') {
            parts.push(cur);
            cur = [];
        } else {
            cur.push(node);
        }
    }
    parts.push(cur);
    return parts;
}

function flattenItems(nodes, items = []) {
    for (const node of nodes) {
        if (isSpace(node)) continue;
        if (isNode(node, 'LatexText') && node.text === '$') continue;
        if (isNode(node, 'LatexCommand') && DROP_COMMANDS.has(node.text)) continue;
        if (isNode(node, 'LatexArgsNullSeparated') || isNode(node, 'LatexArgsSpaceSeparated')) {
            flattenItems(kids(node), items);
            continue;
        }
        if (isNode(node, 'LatexLeft') || isNode(node, 'LatexRight')) {
            const rest = kids(node).filter((child) => {
                if (isSpace(child)) return false;
                if (isNode(child, 'LatexCommand') && (DROP_COMMANDS.has(child.text) || child.text === '\\left' || child.text === '\\right'))
                    return false;
                if (isNode(child, 'LatexText') && ['.', '(', ')', '[', ']', '|', '$'].includes(child.text))
                    return false;
                return true;
            });
            flattenItems(rest, items);
            continue;
        }
        items.push(node);
    }
    return items;
}

// OCR can write f\:x_i or f x_i for f\left.x_i\right. under a sum.
// Require both a bound index and an explicit call of the same head elsewhere.
function indexedCall(name, args, ctx) {
    if (args.length !== 1 || !ctx.binders.length || !isNode(args[0], 'LatexInfix')
        || args[0].operator?.text !== '_' || !ctx.binders.includes(identifierOf(args[0].right)))
        return false;
    return ctx.callHeads?.().has(name);
}

function explicitCallHeads(tree, names = new Set()) {
    const args = kids(tree);
    for (const [i, child] of args.entries()) {
        if (i && sizingDelims(child)) {
            const name = identifierOf(args[i - 1]);
            if (name) names.add(name);
        }
        explicitCallHeads(child, names);
    }
    return names;
}

function convertSequence(nodes, ctx) {
    const items = flattenItems(nodes);
    if (!items.length) return '';
    if (items.length === 1) return convert(items[0], ctx);

    // In "∀ x ∈ S, P" the CST ends the quantifier at S. The comma and
    // predicate are siblings, and the membership's left operand holds ∀ x.
    if (isNode(items[0], 'LatexQuantifier') && items[1].text === ',') {
        const [domain] = kids(items[0]);
        if (isNode(domain, 'LatexInfix') && INFIX_HEAD[domain.operator?.text] === 'In') {
            const [op, variable] = flattenItems([domain.left]);
            const head = QUANT_HEAD[op?.text];
            const name = identifierOf(variable);
            if (head && name) {
                const bound = { In: ['?0', convert(domain.right, ctx)] };
                const local = { ...ctx, binders: [...ctx.binders, name] };
                return { [head]: [bound, convertSequence(items.slice(2), local)] };
            }
        }
    }

    // `\left. a \right/ b` is the printer's flat division.
    const first = sizingDelims(items[0]);
    if (first?.left === '.' && first.right === '/')
        return { Div: [convertSequence(first.body, ctx), convertSequence(items.slice(1), ctx)] };
    const slash = items.findIndex((item, i) => i > 0 && isNode(item, 'LatexInfix') && item.operator?.text === '/' && isNode(item.left, 'LatexCaret'));
    if (slash > 0) {
        const leftItems = items.slice(0, slash).filter((item) => !isNode(item, 'LatexLeft') && !isNode(item, 'LatexRight') && plainText(item) !== '.' && item.text !== '.');
        const rightNode = items[slash].right;
        const rightItems = items.slice(slash + 1);
        const lhs = convertSequence(leftItems, ctx);
        const rhs = rightItems.length ? convertSequence([rightNode, ...rightItems], ctx) : convert(rightNode, ctx);
        return { Div: [lhs, rhs] };
    }

    // Property chain `M.real` and application `Integrable f μ`.
    const pieces = [];
    for (let i = 0; i < items.length; i++) {
        const item = items[i];
        if (isNode(item, 'LatexText') && item.text === '.' && pieces.length && i + 1 < items.length) {
            const field = identifierOf(items[i + 1]) ?? plainText(items[i + 1]);
            const recv = pieces.pop();
            pieces.push({ property: true, recv, field });
            i += 1;
            continue;
        }
        pieces.push(item);
    }
    if (pieces.length === 1) {
        const only = pieces[0];
        if (only && only.property)
            return propertyJson(only, [], ctx);
        return convert(only, ctx);
    }

    // `\colorbox{color}{body}` and `\mathord{body}` are printer wrappers.
    if (isNode(pieces[0], 'LatexText') && (pieces[0].text === '\\colorbox' || pieces[0].text === '\\color')) {
        const body = pieces[pieces[0].text === '\\colorbox' ? 2 : pieces.length - 1] ?? pieces[pieces.length - 1];
        return convert(body, ctx);
    }
    if (isNode(pieces[0], 'LatexText') && pieces[0].text === '\\mathord')
        return convertSequence(pieces.slice(1), ctx);

    const head = pieces[0];
    const rest = pieces.slice(1);
    if (head && head.property)
        return propertyJson(head, rest, ctx);

    const headName = identifierOf(head);
    if (headName === '·' || plainText(head) === '·')
        return { '·': rest.map((arg) => convert(arg, ctx)).filter(dropEmpty) };
    if (headName && isMathVariable(headName) && (sizingDelims(rest[0]) || indexedCall(headName, rest, ctx)))
        return [leaf(headName, ctx), ...rest.map(arg => convert(arg, ctx)).filter(dropEmpty)];
    if (headName && isMathVariable(headName))
        return '_';
    if (headName && !CONSTANT_HEADS.has(headName)) {
        return { [capHead(headName)]: rest.map((arg) => convert(arg, ctx)).filter(dropEmpty) };
    }
    const headJson = convert(head, ctx);
    const headKey = headOfJson(headJson);
    if (headKey) {
        const args = [...(headJson[headKey] ?? []), ...rest.map((arg) => convert(arg, ctx)).filter(dropEmpty)];
        return { [headKey]: args };
    }
    // A variable head is an anonymous application, matching Lean `toJSON`.
    return '_';
}

function propertyJson(prop, rest, ctx) {
    const field = capHead(String(prop.field ?? '').replace(/\\_/g, '_'));
    const recvName = identifierOf(prop.recv);
    const namespace = recvName && !isMathVariable(recvName) && recvName !== 'π';
    const args = [];
    if (!namespace) {
        const recv = convert(prop.recv, ctx);
        if (dropEmpty(recv)) args.push(recv);
    }
    for (const arg of rest) {
        const json = convert(arg, ctx);
        if (dropEmpty(json)) args.push(json);
    }
    return { [field || 'Property']: args };
}

function convertFrac(node, ctx) {
    const args = kids(node).slice(1);
    return { Div: args.map((arg) => convert(arg, ctx)) };
}

function convertBinary(node, ctx) {
    const op = kids(node)[0]?.text;
    if (op === '\\frac' || op === '\\dfrac' || op === '\\tfrac')
        return convertFrac(node, ctx);
    if (op === '\\color' || op === '\\textcolor')
        return convert(kids(node)[kids(node).length - 1], ctx);
    if (op === '\\binom')
        return { Binom: kids(node).slice(1).map((arg) => convert(arg, ctx)) };
    return convertSequence(kids(node), ctx);
}

function convertSizing(node, ctx) {
    const info = sizingDelims(node);
    if (!info) return convertSequence(kids(node), ctx);
    const left = info.left;
    const right = info.right;
    const bodyNodes = info.body;
    if (left.includes('|') || left.includes('\\lvert') || left.includes('\\lVert') || left.includes('\\Vert')) {
        const head = left.includes('Vert') || left.includes('\\|') || left.includes('lVert') ? 'Norm' : 'Abs';
        return { [head]: [convertSequence(bodyNodes, ctx)] };
    }
    if (left.includes('\\{') || left.includes('\\lbrace'))
        return { Brace: splitComma(bodyNodes).map((part) => convertSequence(part, ctx)).filter(dropEmpty) };
    const interval = intervalHead(left, right);
    if (interval) {
        const parts = splitComma(bodyNodes);
        if (parts.length === 2)
            return { [interval]: parts.map((part) => convertSequence(part, ctx)) };
    }
    if (left.includes('(') || left.endsWith('(')) {
        const parts = splitComma(bodyNodes);
        if (parts.length > 1)
            return { Joint: parts.map((part) => convertSequence(part, ctx)).filter(dropEmpty) };
    }
    return convertSequence(bodyNodes, ctx);
}

function scriptBase(node) {
    let cur = node;
    let sub = null;
    let sup = null;
    while (isNode(cur, 'LatexInfix') && (cur.operator?.text === '_' || cur.operator?.text === '^')) {
        if (cur.operator.text === '_' && sub == null) sub = cur.right;
        if (cur.operator.text === '^' && sup == null) sup = cur.right;
        cur = cur.left;
    }
    return { base: cur, sub, sup };
}

function notationHead(node) {
    let root = unwrapPresentation(node) ?? node;
    if (isNode(root, 'LatexUnaryFunction') && ['\\mathcal', '\\mathrm', '\\mathbb', '\\mathbf'].includes(root.operator?.text)) {
        const inner = root.arg;
        const scripted = scriptBase(unwrapPresentation(inner) ?? inner);
        root = root;
        const letterNode = scripted.sup || scripted.sub ? scripted.base : inner;
        const letter = identifierOf(letterNode) ?? plainText(letterNode);
        const exp = plainText(scripted.sup);
        const op = root.operator?.text;
        if (op === '\\mathcal' && letter === 'X' && (exp === '2' || !scripted.sup)) return 'ChiSquare';
        if (op === '\\mathcal' && letter === 'N') return 'Gaussian';
        if (op === '\\mathrm' && letter === 'F') return 'FisherReal';
        if (op === '\\mathbb' && letter === 'P') return 'Prob';
        if (op === '\\mathbb' && letter === 'E') return 'Expect';
        if (op === '\\mathbb' && letter === 'R') return 'Real';
        if (op === '\\mathbb' && letter === 'N') return 'Nat';
    }
    const { base, sub, sup } = scriptBase(root);
    const target = unwrapPresentation(base) ?? base;
    if (isNode(target, 'LatexUnaryFunction') && target.operator?.text === '\\mathcal') {
        const letter = identifierOf(target.arg);
        const exp = plainText(sup);
        if (letter === 'X' && (exp === '2' || exp === ''))
            return 'ChiSquare';
        if (letter === 'N') return 'Gaussian';
    }
    if (isNode(target, 'LatexUnaryFunction') && target.operator?.text === '\\mathrm') {
        const letter = identifierOf(target.arg);
        if (letter === 'F') return 'FisherReal';
    }
    if (isNode(target, 'LatexUnaryFunction') && target.operator?.text === '\\mathbb') {
        const letter = identifierOf(target.arg);
        if (letter === 'P') return 'Prob';
        if (letter === 'E') return 'Expect';
        if (letter === 'R') return 'Real';
        if (letter === 'N') return 'Nat';
    }
    if (identifierOf(target) === '𝔼' || plainText(target) === '𝔼') return 'Expect';
    if (identifierOf(target) === 'ℙ' || plainText(target) === 'ℙ') return 'Prob';
    return null;
}

function applyNotation(node, ctx) {
    const head = notationHead(node);
    if (!head) return null;
    const sized = findSizing(node);
    if (!sized) return { [head]: [] };
    const info = sizingDelims(sized);
    const body = (info?.body ?? []).filter((part) => !(isNode(part, 'LatexText') && (part.text === '(' || part.text === ')')));
    const parts = splitComma(body);
    return { [head]: parts.map((part) => convertSequence(part, ctx)).filter(dropEmpty) };
}

function findSizing(node) {
    const cur = unwrapPresentation(node) ?? node;
    if (!cur) return null;
    if (isNode(cur, 'LatexSizingGroup')) return cur;
    if (isNode(cur, 'LatexUnaryFunction')) return findSizing(cur.arg);
    if (isNode(cur, 'LatexInfix') && (cur.operator?.text === '^' || cur.operator?.text === '_'))
        return findSizing(cur.right) || findSizing(cur.left);
    for (const child of kids(cur)) {
        if (isNode(child, 'LatexSizingGroup')) return child;
        const nested = findSizing(child);
        if (nested) return nested;
    }
    return null;
}

function convertInfix(node, ctx) {
    // `\perp_{i}` / `\sim` and a right operand that swallowed the subscript.
    let opNode = node.operator;
    let right = node.right;
    const leftInfo = operatorInfo(opNode);
    if (isNode(right, 'LatexInfix') && right.operator?.text === '_' && isNode(right.left, 'LatexCaret')) {
        // `\perp_{i} Y` is stored as `\perp` applied to `_{i} Y`.
        const packed = flattenItems(isNode(right.right, 'LatexArgsNullSeparated') || isNode(right.right, 'LatexArgsSpaceSeparated') ? kids(right.right) : [right.right]);
        right = packed.length <= 1 ? packed[0] : { args: packed.slice(1), constructor: { name: 'LatexArgsSpaceSeparated' } };
    }
    const op = leftInfo?.op ?? opNode?.text;
    if (op === '_') {
        const name = identifierOf(node);
        if (name) return leaf(name, ctx);
        return { Get: [convert(node.left, ctx), convert(node.right, ctx)] };
    }
    if (op === '^') {
        const noted = applyNotation(node, ctx);
        if (noted) return noted;
        const lhs = convert(node.left, ctx);
        const rhsText = plainText(node.right).replace(/\s+/g, '');
        // `x^{-1}` is the postfix inverse, the same head Lean stores for `x⁻¹`.
        if (isInverseExponent(node.right)) return { Inv: [lhs] };
        if (rhsText === '2') return { Square: [lhs] };
        if (rhsText === '3') return { Cube: [lhs] };
        if (rhsText === '4') return { Tesseract: [lhs] };
        return { Pow: [lhs, convert(node.right, ctx)] };
    }
    // `\left. a \right/ b` sometimes lands as a slash infix.
    const head = INFIX_HEAD[op];
    if (head === 'Indep' || head === 'Distributed') {
        return { [head]: [convert(node.left, ctx), convert(right, ctx)] };
    }
    if (head)
        return { [head]: [convert(node.left, ctx), convert(right, ctx)] };
    return { [capHead(String(op ?? 'Infix').replace(/^\\/, ''))]: [convert(node.left, ctx), convert(right, ctx)] };
}

function binderName(node) {
    const direct = identifierOf(node);
    if (direct) return direct;
    const text = plainText(unwrapPresentation(node) ?? node).replace(/\s+/g, '');
    const m = /^([\p{L}_][\p{L}\p{N}_]*)/u.exec(text);
    return m ? m[1] : null;
}

function convertQuantifier(node, ctx) {
    const flatAll = flattenItems(kids(node));
    const opItem = flatAll.find((item) => {
        const text = item?.text ?? '';
        return QUANT_HEAD[text] || QUANT_HEAD[text.replace(/[ᵐᶠ]$/u, '')];
    });
    const opText = opItem?.text || '';
    const head = QUANT_HEAD[opText] || QUANT_HEAD[opText.replace(/[ᵐᶠ]$/u, '')] || 'All';
    const flat = flatAll.filter((item) => {
        const text = item?.text ?? '';
        return !QUANT_HEAD[text] && !QUANT_HEAD[text.replace(/[ᵐᶠ]$/u, '')];
    });
    let comma = flat.findIndex((n) => isNode(n, 'LatexText') && n.text === ',');
    const binderNodes = comma >= 0 ? flat.slice(0, comma) : flat.slice(0, 1);
    const bodyNodes = comma >= 0 ? flat.slice(comma + 1) : flat.slice(1);
    const name = binderName(binderNodes[0] ? { args: binderNodes, constructor: { name: 'LatexArgsSpaceSeparated' } } : null)
        ?? binderName(binderNodes[0]);
    // `∀ᵐ ω ∂μ` stores the measure annotation as the domain half of `And`.
    const ae = /[ᵐ]/u.test(opText) || binderNodes.some((n) => plainText(n).includes('∂') || n.text === '\\partial');
    if (name) ctx.binders.push(name);
    try {
        const body = convertSequence(bodyNodes, ctx);
        if (ae) {
            const domain = name ? leaf(name, ctx) : '_';
            return { [head]: [{ And: [domain, '_'] }, body] };
        }
        const bound = name ? leaf(name, ctx) : '_';
        // A typed binder `k : ℕ` keeps the colon domain.
        const colon = binderNodes.findIndex((n) => n.text === ':' || (isNode(n, 'LatexInfix') && n.operator?.text === ':'));
        if (colon >= 0) {
            const domain = convertSequence(binderNodes, ctx);
            return { [head]: [domain, body] };
        }
        return { [head]: [bound, body] };
    } finally {
        if (name) ctx.binders.pop();
    }
}

function operatorText(node) {
    const cur = unwrapPresentation(node) ?? node;
    if (!cur) return '';
    if (cur.text) return cur.text;
    for (const child of flattenItems(kids(cur))) {
        if (child?.text) return child.text;
        const nested = operatorText(child);
        if (nested) return nested;
    }
    return '';
}

// The CST can pack the first factor into the lower script, wrap that script
// in a product, and leave a sized function argument after the product.
function boundedProductOrSum(node, ctx) {
    let script = kids(node)[0];
    const factors = [];
    while (isNode(script, 'LatexInfix') && INFIX_HEAD[script.operator?.text] === 'Mul') {
        factors.push(script.right);
        script = script.left;
    }
    if (!isNode(script, 'LatexInfix') || script.operator?.text !== '_') return;
    const head = BIG_HEAD[script.left?.text];
    if (head !== 'Sum' && head !== 'Prod') return;
    const [limit, ...body] = flattenItems([script.right]);
    const bound = unwrapPresentation(limit);
    if (!isNode(bound, 'LatexInfix')) return;
    const relation = INFIX_HEAD[bound.operator?.text];
    const name = identifierOf(bound.left);
    if (!['Lt', 'Le', 'Gt', 'Ge', 'In', 'Eq'].includes(relation) || !name) return;
    const domain = { [relation]: ['?0', convert(bound.right, ctx)] };
    const local = { ...ctx, binders: [...ctx.binders, name] };
    const tail = kids(node).slice(1);
    if (!factors.length) body.push(...tail);
    let value = convertSequence(body, local) || '_';
    while (factors.length) {
        const factor = factors.pop();
        const rhs = factors.length ? convert(factor, local) : convertSequence([factor, ...tail], local);
        value = { Mul: [value, rhs] };
    }
    return { [head]: [domain, value] };
}

function convertBig(node, ctx) {
    const bounded = boundedProductOrSum(node, ctx);
    if (bounded) return bounded;
    let opNode = kids(node)[0];
    let domainNode = null;
    let bodyNodes = kids(node).slice(1);
    if (isNode(opNode, 'LatexOperatorWithLimits')) {
        domainNode = kids(opNode).find((child) => isNode(child, 'LatexInfix') && child.operator?.text === '_')?.right
            ?? kids(opNode)[1];
        opNode = kids(opNode)[0];
    }
    const opText = operatorText(opNode);
    if (opText === '\\partial' && isNode(opNode, 'LatexInfix') && opNode.operator?.text === '_') {
        // The subscript may contain the following application as well.
        const [index, ...body] = flattenItems([opNode.right, ...bodyNodes]);
        const variable = convert(index, ctx);
        const value = body.length === 2 && isMathVariable(identifierOf(body[0])) && ctx.binders.includes(identifierOf(body[1]))
            ? body.map(arg => convert(arg, ctx))
            : convertSequence(body, ctx);
        return { Deriv: [variable, value] };
    }
    if (opText === '\\partial')
        return convertSequence(bodyNodes, ctx);
    const head = notationHead(node) || BIG_HEAD[opText] || (plainText(opNode) === '𝔼' || identifierOf(opNode) === '𝔼' ? 'Expect' : null) || (plainText(opNode) === 'ℙ' ? 'Prob' : null) || 'Sum';
    if (domainNode) {
        const packed = flattenItems(
            isNode(domainNode, 'LatexArgsNullSeparated') || isNode(domainNode, 'LatexArgsSpaceSeparated')
                ? kids(domainNode)
                : [domainNode],
        );
        const domain = packed.length ? convert(packed[0], ctx) : '_';
        const body = bodyNodes.length
            ? convertSequence(bodyNodes, ctx)
            : (packed.length > 1 ? convertSequence(packed.slice(1), ctx) : '_');
        return { [head]: [domain, body === '' ? '_' : body] };
    }
    if (!bodyNodes.length) {
        const inner = flattenItems(kids(opNode)).filter((child) => child?.text !== opText);
        if (!inner.length) return { [head]: [] };
        return { [head]: [convertSequence(inner, ctx)] };
    }
    if (bodyNodes.length === 1) return { [head]: [convert(bodyNodes[0], ctx)] };
    const body = convert(bodyNodes[bodyNodes.length - 1], ctx);
    const domain = convert(bodyNodes[0], ctx);
    return { [head]: [domain, body].filter(dropEmpty) };
}

function convert(node, ctx) {
    if (node == null) return '';
    node = unwrapPresentation(node) ?? node;
    if (isSpace(node)) return '';

    const noted = applyNotation(node, ctx);
    if (noted && (findSizing(node) || isNode(node, 'LatexUnaryFunction') || isNode(node, 'LatexInfix')))
        return noted;

    if (isNode(node, 'LatexInfix') && node.operator?.text === '_' && ctx.binders.includes(identifierOf(node.right)))
        return { Get: [convert(node.left, ctx), convert(node.right, ctx)] };
    const ident = identifierOf(node);
    if (ident) return leaf(ident, ctx);

    if (isNode(node, 'LatexNumber')) return node.text;
    if (isNode(node, 'LatexText') || isNode(node, 'LatexCommand')) {
        if (node.text === ',' || node.text === '.' || node.text === ';' || node.text === '$' || node.text === '·')
            return node.text === '·' ? { '·': [] } : '';
        if (node.text === '\\colorbox' || node.text === '\\mathord' || node.text === '\\color') return '';
        if (GREEK[node.text]) return leaf(GREEK[node.text], ctx);
        if (node.text === '\\infty') return { Infty: [] };
        if (node.text === '\\partial') return '';
        return leaf(node.text, ctx);
    }
    if (isNode(node, 'LatexBinary')) return convertBinary(node, ctx);
    if (isNode(node, 'LatexInfix')) return convertInfix(node, ctx);
    if (isNode(node, 'LatexSizingGroup') || isNode(node, 'LatexParenthesisGroup') || isNode(node, 'LatexBracketGroup'))
        return convertSizing(node, ctx);
    if (isNode(node, 'LatexQuantifier')) return convertQuantifier(node, ctx);
    if (isNode(node, 'LatexBigOperator') || isNode(node, 'LatexBigOperatorViaCommand') || isNode(node, 'LatexMathOp'))
        return convertBig(node, ctx);
    if (isNode(node, 'LatexUnaryFunction')) {
        const op = node.operator?.text ?? '';
        if (op === '\\sqrt') return { Sqrt: [convert(node.arg, ctx)] };
        if (op === '\\mathcal' || op === '\\mathrm' || op === '\\mathbb' || op === '\\mathbf') {
            const noted = applyNotation(node, ctx);
            if (noted) return noted;
        }
        const name = identifierOf(node);
        if (name) return leaf(name, ctx);
        return convert(node.arg, ctx);
    }
    if (isNode(node, 'LatexUnaryOperator'))
        return { [capHead(String(node.operator?.text ?? 'Neg').replace(/^\\/, '') || 'Neg')]: [convert(node.arg, ctx)] };
    if (isNode(node, 'LatexArgsNullSeparated') || isNode(node, 'LatexArgsSpaceSeparated') || isNode(node, 'LatexDocument') || isNode(node, 'LatexEnvironment'))
        return convertSequence(kids(node), ctx);
    if (isNode(node, 'LatexLeft') || isNode(node, 'LatexRight'))
        return convertSequence(kids(node).slice(1), ctx);
    if (kids(node).length) return convertSequence(kids(node), ctx);
    return '';
}

function fingerprintFormat(json) {
    if (json == null || json === '') return '';
    if (typeof json === 'string') return json;
    if (Array.isArray(json)) return json.map(fingerprintFormat).join('');
    const head = Object.keys(json)[0];
    const children = json[head];
    if (!Array.isArray(children)) return head;
    return head + children.map((child) => {
        const text = fingerprintFormat(child);
        return text === '' ? '' : `(${text})`;
    }).join('');
}

/**
 * @param {string|object} source LaTeX source or a CST node from `LatexParser`
 * @param {{ leaves?: Map<string, number>, binders?: string[] }} [ctx]
 */
export function latexToFingerprint(source, ctx = { leaves: new Map(), binders: [] }) {
    ctx.leaves ??= new Map();
    ctx.binders ??= [];
    const tree = typeof source === 'string' ? new LatexParser().build(source) : source;
    let heads;
    return convert(tree, { ...ctx, callHeads: () => heads ??= explicitCallHeads(tree) });
}

export function latexFingerprintString(source) {
    return fingerprintFormat(latexToFingerprint(source));
}

export { fingerprintFormat };
