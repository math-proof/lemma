/**
 * LaTeX math parser, ported from `patch/parser/latex.py`.
 *
 * Reuses `AbstractParser`, `Node`, `Closable`, and `MatchTrait` from
 * `./node.js`. `LatexParser.build` walks the source one character at a time
 * and returns a `LatexDocument` whose `String(tree)` reprints the formula.
 */
import { AbstractParser, Node, Closable, MatchTrait } from './node.js';

const paired_commands = [
    '\\lvert', '\\rvert',
    '\\lVert', '\\rVert',
    '\\lceil', '\\rceil',
    '\\lfloor', '\\rfloor',
    '\\langle', '\\rangle',
    '\\lbrace', '\\rbrace',
    '\\llbracket', '\\rrbracket',
];
const self_group_operators = ['\\big', '\\Big', '\\bigg', '\\Bigg'];
const group_operators = {
    '\\right': '\\left',
    '\\bigr': '\\bigl',
    '\\Bigr': '\\Bigl',
    '\\biggr': '\\biggl',
    '\\Biggr': '\\Biggl',
};
const left_operators = Object.values(group_operators);
const right_operators = Object.keys(group_operators);

const spaces = ['\\ ', '\\:', '\\,', '\\;', '\\!', '\\enspace', '\\thinspace', '\\negthinspace', '\\quad', '\\qquad', '\\displaystyle'];
let minus = '−–－';
const input_priority = {
    '＋': 65,
    '+': 65,
    '-': 65,
    '×': 70,
    '*': 70,
    '÷': 70,
    '/': 70,
    '\\%': 70,
    '@': 70,
    '=': 50,
    '≡': 50,
    '≈': 50,
    '!=': 50,
    '≠': 50,
    '<': 50,
    '>': 50,
    '≤': 50,
    '≥': 50,
    '^': 80,
    '_': 80,
    '∈': 50,
    '∋': 50,
    '\\pm': 65,
    '\\mp': 65,
    '\\in': 50,
    '\\ni': 50,
    '\\subset': 50,
    '\\subseteq': 50,
    '\\supset': 50,
    '\\supseteq': 50,
    '\\notin': 50,
    '\\ne': 50,
    '\\neq': 50,
    '\\approx': 50,
    '\\lt': 50,
    '\\gt': 50,
    '\\leq': 50,
    '\\le': 50,
    '\\geq': 50,
    '\\ge': 50,
    '\\mid': 50,
    '\\nmid': 50,
    '\\parallel': 50,
    '\\nparallel': 50,
    '\\perp': 50,
    '\\implies': 25,
    '\\rightarrow': 25,
    '\\Rightarrow': 23,
    '\\leftarrow': 19,
    '\\Leftarrow': 19,
    '\\iff': 20,
    '\\leftrightarrow': 20,
    '\\Leftrightarrow': 20,
    '\\mapsto': 50,
    '\\circ': 90,
    '\\cdot': 70,
    '\\times': 70,
    '\\mod': 70,
    '\\bmod': 70,
    '\\pmod': 70,
    '\\cup': 65,
    '\\cap': 70,
    '\\setminus': 70,
    '\\subsetneq': 50,
    '\\supsetneq': 50,
    '\\triangle': 50,
    '\\simeq': 50,
    '\\approxeq': 50,
    '\\cong': 50,
    '\\to': 50,
    '\\hookrightarrow': 50,
    '\\twoheadrightarrow': 50,
    '\\equiv': 50,
    '\\sim': 50,
    '\\land': 35,
    '\\wedge': 35,
    '\\lor': 30,
    '\\vee': 30,
    '|': 33,
    '\\vdash': 50,
    '\\vDash': 50,
    '\\doteq': 50,
    '\\triangleq': 50,
    '\\ll': 50,
    '\\gg': 50,
    '\\prec': 50,
    '\\succ': 50,
    '\\preceq': 50,
    '\\succeq': 50,
    '\\asymp': 50,
    '\\propto': 50,
    '\\bowtie': 50,
    '\\div': 70,
    '\\oplus': 70,
    '\\otimes': 70,
    '\\odot': 70,
    '\\oslash': 50,
    '\\ast': 70,
    '\\star': 70,
    '\\dagger': 50,
    '\\ddagger': 50,
    '\\nsubset': 50,
    '\\nsubseteq': 50,
    '\\nsupset': 50,
    '\\nsupseteq': 50,
    '&': 25,
    '\\\\': 5,
    ':': 19,
};
for (const o of minus)
    input_priority[o] = 65;
minus += '-';

const right_associative_operators = new Set([
    '^',
    '=', '≡', '≈', '≠',
    '<', '>', '≤', '≥',
    '\\implies',
    '\\rightarrow',
    '\\Rightarrow',
    '\\mapsto',
]);

const big_operator_priority = {
    '\\sum': 67,
    '\\prod': 67,
    '\\coprod': 67,
    '\\int': 67,
    '∫': 67,
    '∬': 67,
    '∭': 67,
    '\\oint': 67,
    '\\bigcap': 60,
    '\\bigcup': 60,
    '\\bigsqcup': 60,
    '\\bigvee': 50,
    '\\bigwedge': 50,
    '\\biguplus': 67,
    '\\iint': 67,
    '\\iiint': 67,
    '\\iiiint': 67,
    '\\idotsint': 67,
    '\\bigoplus': 67,
    '\\bigotimes': 67,
    '\\bigodot': 67,
    '\\nabla': 67,
    '\\partial': 67,
    '\\min': 67,
    '\\max': 67,
    '\\inf': 67,
    '\\sup': 67,
    '⨅': 60,
    '⨆': 60,
};

const unary_math_functions = [
    '\\arg',
    '\\sin', '\\sinh',
    '\\cos', '\\cosh',
    '\\tan', '\\tanh',
    '\\cot', '\\coth',
    '\\sec',
    '\\csc',
    '\\arcsin',
    '\\arccos',
    '\\arctan',
    '\\exp',
    '\\Re', '\\Im',
    '\\lnot',
    '\\surd',
];

const frac = ['\\frac', '\\dfrac', '\\tfrac'];

const starred_commands = [
    'part', 'chapter', 'section', 'subsection', 'subsubsection', 'paragraph', 'subparagraph',
    'tag',
    'equation', 'align', 'gather', 'multline', 'flalign', 'alignat', 'displaymath',
    'figure', 'table', 'eqnarray',
    'caption', 'tabular', 'frame', 'sideset',
    'proof', 'theorem', 'lemma', 'corollary',
    'verbatim', 'newcommand',
    'filecontents', 'cite', 'footnote', 'thanks', 'footnotemark', 'linebreak', 'nolinebreak', 'pagebreak', 'nopagebreak',
    'operatorname',
];
const starred_command_match = new Set(starred_commands.map((cmd) => '\\' + cmd));

const greek_commands = [
    '\\alpha', '\\beta', '\\gamma', '\\delta', '\\epsilon', '\\zeta', '\\eta', '\\theta', '\\iota', '\\kappa', '\\lambda', '\\mu', '\\nu', '\\xi', '\\omicron', '\\pi', '\\rho', '\\sigma', '\\tau', '\\upsilon', '\\phi', '\\chi', '\\psi', '\\omega',
    '\\Gamma', '\\Delta', '\\Theta', '\\Lambda', '\\Xi', '\\Pi', '\\Sigma', '\\Upsilon', '\\Phi', '\\Psi', '\\Omega',
    '\\aleph', '\\angle',
    '\\infty', '\\emptyset',
    '\\ldots', '\\cdots', '\\vdots', '\\ddots',
    ...paired_commands, '\\{', '\\}',
    ...spaces, '\\hline',
];

const unary_function_commands = [
    '\\boxed',
    '\\text', '\\textbf',
    '\\overline', '\\underline',
    '\\overbrace', '\\underbrace',
    '\\acute',
    '\\substack',
    '\\mathbf', '\\mathrm', '\\mathit', '\\mathcal', '\\mathsf', '\\mathtt', '\\mathbb', '\\mathfrak', '\\mathscr',
    '\\boldsymbol', '\\pmb',
    '\\dot', '\\ddot', '\\dddot', '\\ddddot', '\\vec', '\\breve', '\\bar', '\\tilde',
    '\\tiny', '\\small', '\\normalsize',
    '\\large', '\\Large', '\\LARGE',
    '\\huge', '\\Huge',
    '\\phantom', '\\hphantom', '\\vphantom',
    '\\mspace', '\\hspace',
    ...unary_math_functions,
];

const binary_commands = [
    ...frac,
    '\\binom',
    '\\stackrel',
    '\\color',
    '\\textcolor',
    '\\overset',
    '\\underset',
    '\\operatorname',
    '\\rule',
];

function isAlpha(text) {
    return typeof text === 'string' && text.length > 0 && [...text].every((ch) => /\p{L}/u.test(ch));
}

function isDigit(text) {
    return typeof text === 'string' && text.length > 0 && /^\d+$/.test(text);
}

function last(args) {
    return args[args.length - 1];
}

function bindCases(cls, groups, fallback) {
    const table = Object.create(null);
    for (const [keys, fn] of groups) {
        for (const key of keys)
            table[key] = fn;
    }
    cls.case = table;
    cls.caseDefault = fallback;
}

function lookupCase(node, token) {
    let cls = node.constructor;
    let fallback = null;
    while (cls && cls !== Function.prototype) {
        if (cls.case && Object.prototype.hasOwnProperty.call(cls.case, token))
            return cls.case[token];
        if (!fallback && cls.caseDefault)
            fallback = cls.caseDefault;
        cls = Object.getPrototypeOf(cls);
    }
    return fallback;
}

class LatexNode extends MatchTrait(Node) {
    constructor(kwargs = {}, parent = null) {
        super(kwargs ?? {}, parent);
    }

    get is_LatexCaret() { return false; }
    get is_LatexText() { return false; }
    get is_LatexBinary() { return false; }
    get is_LatexArgs() { return false; }

    get end_idx() {
        if (this.kwargs.end_idx != null)
            return this.kwargs.end_idx;
        const text = this.text ?? '';
        return (this.start_idx ?? 0) + [...String(text)].length;
    }

    set end_idx(end_idx) {
        this.kwargs.end_idx = end_idx;
    }

    parse(token, kwargs = {}) {
        const fun = lookupCase(this, token);
        if (fun)
            return fun.call(this, token, kwargs);
        return this.case_default(token, kwargs);
    }

    replace(old, neu) {
        const i = this.args.indexOf(old);
        if (i < 0)
            throw new Error('replace is unexpected for ' + this.constructor.name);
        if (Array.isArray(neu)) {
            this.args.splice(i, 1, ...neu);
            for (const el of neu)
                el.parent = this;
        } else {
            this.args[i] = neu;
            neu.parent = this;
        }
    }

    toString() {
        const format = this.strFormat();
        if (this.args.length > 0)
            return format.format(...this.args.map((arg) => String(arg)));
        return format;
    }

    case_space(_token, kwargs) {
        return this.parent.insert_space(this, kwargs);
    }

    case_newline(_token, kwargs) {
        return new NewLineParser(this, true, kwargs);
    }

    case_backslash(_token, kwargs) {
        return new CommandParser(this, kwargs);
    }

    case_infix(token, kwargs) {
        return this.parent.insert_infix(this, token, kwargs);
    }

    case_star(_token, kwargs) {
        if (this instanceof LatexCaret || this instanceof LatexLeft || (this instanceof LatexText && (this.text === '(' || this.text === '[')))
            return this.parent.insert_unary(this, this.unary_operator['*'], kwargs);
        return this.parent.insert_infix(this, '*', kwargs);
    }

    case_plus_minus(token, kwargs) {
        if (this instanceof LatexCaret || this instanceof LatexLeft || (this instanceof LatexCommand && !(this.parent instanceof LatexArgsNullSeparated) && !(this.parent instanceof LatexArgsSpaceSeparated) && spaces.includes(this.text)))
            return this.parent.insert_unary(this, this.unary_operator[token], kwargs);
        if (this instanceof LatexBrace && this.parent instanceof LatexUnaryFunction && (this.parent.operator.text === '\\text' || this.parent.operator.text === '\\textbf') && (this.arg instanceof LatexArgsSpaceSeparated || this.arg instanceof LatexArgsNullSeparated) && this.arg.args.every((arg) => arg instanceof LatexText))
            return this.parent.parent.insert_unary(this.parent, this.unary_operator[token], kwargs);
        return this.parent.insert_infix(this, token, kwargs);
    }

    case_at(_token, kwargs) {
        if (this instanceof LatexCaret || this instanceof LatexLeft || (this instanceof LatexText && (this.text === '(' || this.text === '[')))
            return this.parent.insert_unary(this, this.unary_operator['@'], kwargs);
        return this.parent.insert_infix(this, '@', kwargs);
    }

    case_lt(_token, kwargs) {
        return this.parent.insert_lt(this, kwargs);
    }

    case_gt(_token, kwargs) {
        return this.parent.insert_gt(this, kwargs);
    }

    case_amp(_token, kwargs) {
        return this.parent.insert_infix(this, '&', kwargs);
    }

    case_newline_cmd(_token, kwargs) {
        return this.parent.insert_infix(this, '\\\\', kwargs);
    }

    case_tag(token, kwargs) {
        return this.parent.insert_tag(this, token, kwargs);
    }

    case_command(token, kwargs) {
        return this.parent.insert_command(this, token, kwargs);
    }

    get unary_operator() {
        const unary_operator = {
            '\\not': (arg) => new LatexNot(arg),
            '\\begin': (arg) => new LatexBegin(arg),
            '\\end': (arg) => new LatexEnd(arg),
            '\\mathop': (arg) => new LatexMathOp(arg),
            '+': (arg) => new LatexUnaryOperator(new LatexText('+'), arg),
            '*': (arg) => new LatexUnaryOperator(new LatexText('*'), arg),
            '@': (arg) => new LatexUnaryOperator(new LatexText('@'), arg),
            '\\pm': (arg) => new LatexUnaryOperator(new LatexCommand('\\pm'), arg),
            '\\mp': (arg) => new LatexUnaryOperator(new LatexCommand('\\mp'), arg),
        };
        for (const o of minus)
            unary_operator[o] = (arg) => new LatexUnaryOperator(new LatexText(o), arg);
        return unary_operator;
    }

    case_unary(token, kwargs) {
        return this.parent.insert_unary(this, this.unary_operator[token], kwargs);
    }

    case_group(token, kwargs) {
        const Ctor = left_operators.includes(token) ? LatexLeft : LatexRight;
        return this.parent.insert_unary(this, (caret) => new Ctor([new LatexCommand(token), caret]), kwargs);
    }

    case_self_group(token, kwargs) {
        return this.parent.insert_unary(this, (caret) => new LatexLeft([new LatexCommand(token), caret]), kwargs);
    }

    case_sqrt(_token, kwargs) {
        return this.parent.insert_optional_unary_function(this, '\\sqrt', kwargs);
    }

    case_unary_function(token, kwargs) {
        return this.parent.insert_unary_function(this, token, kwargs);
    }

    case_binary(token, kwargs) {
        return this.parent.insert_binary(this, token, kwargs);
    }

    case_big_operator(token, kwargs) {
        return this.parent.insert_big_operator(this, token, kwargs);
    }

    case_big_operator_via_command(token, kwargs) {
        return this.parent.insert_big_operator_via_command(this, token, kwargs);
    }

    case_quantifier(token, kwargs) {
        return this.parent.insert_quantifier(this, token, kwargs);
    }

    case_superscript(token, kwargs) {
        const quantifier = this.parent;
        if (quantifier instanceof LatexQuantifier && quantifier.accepts_superscript(this))
            return quantifier.insert_superscript(this, token, kwargs);
        return this.parent.insert_token(this, token, kwargs);
    }

    case_limit_modifier(token, kwargs) {
        return this.parent.insert_limit_modifier(this, token, kwargs);
    }

    case_delimiter(token, kwargs) {
        return this.parent.insert_delimiter(this, token, kwargs);
    }

    case_bar(_token, kwargs) {
        if (this.parent instanceof LatexLeftRight && this instanceof LatexCaret)
            return this.parent.insert_delimiter(this, '|', kwargs);
        if (this instanceof LatexCaret || (this instanceof LatexText && ['(', '[', ',', '{'].includes(this.text)))
            return this.parent.insert_delimiter(this, '|', kwargs);
        if (this.closes_abs_bar())
            return this.parent.insert_delimiter(this, '|', kwargs);
        return this.parent.insert_infix(this, '|', kwargs);
    }

    case_slash(_token, kwargs) {
        // `\left/` / `\right/` take `/` as a sizing delimiter.
        // Elsewhere `/` is division.
        if (this.parent instanceof LatexLeftRight && this instanceof LatexCaret)
            return this.parent.insert_delimiter(this, '/', kwargs);
        return this.parent.insert_infix(this, '/', kwargs);
    }

    case_left_brace(_token, kwargs) {
        return this.parent.insert_left_brace(this, kwargs);
    }

    case_right_brace(_token, kwargs) {
        return this.push_right_brace(kwargs);
    }

    case_comma(_token, kwargs) {
        return this.parent.insert_comma(this, kwargs);
    }

    case_semicolon(_token, kwargs) {
        return this.parent.insert_semicolon(this, kwargs);
    }

    case_digit(token, kwargs) {
        return this.parent.insert_digit(this, token, kwargs);
    }

    case_default(token, kwargs) {
        return this.parent.insert_token(this, token, kwargs);
    }

    insert_newline(caret, newline_count, indent, kwargs = {}) {
        if (caret instanceof LatexCaret)
            caret.start_idx = kwargs.start_idx + newline_count + indent;
        return caret;
    }

    insert_space(caret, kwargs = {}) {
        if (caret instanceof LatexCaret)
            caret.start_idx = kwargs.start_idx;
        return caret;
    }

    insert_unary(self, func, kwargs = {}) {
        let caret;
        let neu;
        if (self instanceof LatexCaret) {
            caret = self;
            neu = func(caret);
        } else {
            caret = new LatexCaret(kwargs);
            neu = func(caret);
            neu = new LatexArgsSpaceSeparated([self, neu]);
        }
        this.replace(self, neu);
        return caret;
    }

    insert_left_brace(caret, kwargs = {}) {
        if (this.parent instanceof LatexExprWithLimits && this === this.parent.args[0] && this.parent.args.length === 1 && caret instanceof LatexBrace) {
            caret = new LatexCaret(kwargs);
            this.parent.push(caret);
        }
        return caret.push_left_brace(kwargs);
    }

    push_right_brace(kwargs = {}) {
        if (this.parent)
            return this.parent.push_right_brace(kwargs);
    }

    insert_comma(caret, kwargs = {}) {
        if (caret instanceof LatexNumber)
            return caret.push_token(',', kwargs);
        if (this.parent)
            return this.parent.insert_comma(this, kwargs);
    }

    insert_semicolon(caret, kwargs = {}) {
        if (this.parent)
            return this.parent.insert_semicolon(this, kwargs);
    }

    push_left_brace(kwargs = {}) {
        const caret = new LatexCaret(kwargs);
        this.parent.replace(this, new LatexArgsNullSeparated([this, new LatexBrace(caret)]));
        return caret;
    }

    push_token(word, kwargs = {}) {
        if (word) {
            const neu = new LatexText(word, kwargs);
            this.parent.replace(this, new LatexArgsSpaceSeparated([this, neu]));
            return neu;
        }
        return this;
    }

    push_big_operator_via_command(operator, kwargs = {}) {
        const caret = new LatexCommand(operator, kwargs);
        this.parent.replace(this, new LatexArgsSpaceSeparated([this, new LatexBigOperatorViaCommand([caret])]));
        return caret;
    }

    insert_big_operator_via_command(caret, operator, kwargs = {}) {
        return caret.push_big_operator_via_command(operator, kwargs);
    }

    push_quantifier(operator, kwargs = {}) {
        if (this.parent instanceof LatexQuantifier)
            return LatexLeft.prototype.push_quantifier.call(this, operator, kwargs);
        const caret = new LatexCommand(operator, kwargs);
        this.parent.replace(this, new LatexArgsSpaceSeparated([this, new LatexQuantifier([caret])]));
        return caret;
    }

    insert_quantifier(caret, operator, kwargs = {}) {
        return caret.push_quantifier(operator, kwargs);
    }

    push_big_operator(operator, kwargs = {}) {
        if (this.parent instanceof LatexBigOperator)
            return LatexLeft.prototype.push_big_operator.call(this, operator, kwargs);
        const caret = new LatexCommand(operator, kwargs);
        this.parent.replace(this, new LatexArgsSpaceSeparated([this, new LatexBigOperator([caret])]));
        return caret;
    }

    insert_big_operator(caret, operator, kwargs = {}) {
        return caret.push_big_operator(operator, kwargs);
    }

    unboxed() {}

    is_hline() {}

    is_space() {}

    is_text() {}

    has_unmatched_left() {
        return this.args.some((arg) => arg.has_unmatched_left());
    }

    closes_abs_bar() {
        let node = this;
        while (node != null) {
            const args = node.args;
            if (args && args.length) {
                let bars = 0;
                for (const arg of args) {
                    if (arg instanceof LatexText && arg.text === '|')
                        bars += 1;
                    else if (arg.args && arg.args.length)
                        bars += arg.args.filter((child) => child instanceof LatexText && child.text === '|').length;
                }
                if (bars % 2 === 1)
                    return true;
            }
            if (node instanceof LatexParenthesisGroup || node instanceof LatexBracketGroup || node instanceof LatexSizingGroup || node instanceof LatexBrace || node instanceof LatexLeft || node instanceof LatexDocument)
                break;
            node = node.parent;
        }
        return false;
    }

    inside_unmatched_left() {
        let parent = this.parent;
        while (parent != null) {
            if (parent.is_LatexLeft)
                return true;
            parent = parent.parent;
        }
        return false;
    }
}

const infixKeys = Object.keys(input_priority).filter((key) => !['+', '＋', '*', '@', '|', '/', '<', '>', '&', '\\\\', ...minus].includes(key));

bindCases(LatexNode, [
    [[' '], LatexNode.prototype.case_space],
    [['\n'], LatexNode.prototype.case_newline],
    [['\\'], LatexNode.prototype.case_backslash],
    [infixKeys, LatexNode.prototype.case_infix],
    [['*'], LatexNode.prototype.case_star],
    [['+', '＋', ...minus], LatexNode.prototype.case_plus_minus],
    [['@'], LatexNode.prototype.case_at],
    [['<'], LatexNode.prototype.case_lt],
    [['>'], LatexNode.prototype.case_gt],
    [['&'], LatexNode.prototype.case_amp],
    [['\\\\'], LatexNode.prototype.case_newline_cmd],
    [['\\tag', '\\tag*'], LatexNode.prototype.case_tag],
    [greek_commands, LatexNode.prototype.case_command],
    [['\\not', '\\begin', '\\end', '\\mathop'], LatexNode.prototype.case_unary],
    [[...left_operators, ...right_operators], LatexNode.prototype.case_group],
    [self_group_operators, LatexNode.prototype.case_self_group],
    [['\\sqrt'], LatexNode.prototype.case_sqrt],
    [unary_function_commands, LatexNode.prototype.case_unary_function],
    [binary_commands, LatexNode.prototype.case_binary],
    [Object.keys(big_operator_priority), LatexNode.prototype.case_big_operator],
    [['\\lim', '\\limsup', '\\liminf', '\\det', '\\Pr'], LatexNode.prototype.case_big_operator_via_command],
    [['\\forall', '\\exists', '\\nexists', '∀', '∃', '∄'], LatexNode.prototype.case_quantifier],
    [['ᵐ', 'ᶠ'], LatexNode.prototype.case_superscript],
    [['\\limits', '\\nolimits'], LatexNode.prototype.case_limit_modifier],
    [['.', '(', ')', '[', ']'], LatexNode.prototype.case_delimiter],
    [['|'], LatexNode.prototype.case_bar],
    [['/'], LatexNode.prototype.case_slash],
    [['{'], LatexNode.prototype.case_left_brace],
    [['}'], LatexNode.prototype.case_right_brace],
    [[','], LatexNode.prototype.case_comma],
    [[';'], LatexNode.prototype.case_semicolon],
    [[...'0123456789'], LatexNode.prototype.case_digit],
], LatexNode.prototype.case_default);

class LatexCaret extends LatexNode {
    get is_LatexCaret() { return true; }

    push_token(word, kwargs = {}) {
        const neu = new LatexText(word, kwargs);
        this.parent.replace(this, neu);
        return neu;
    }

    strFormat() {
        return '';
    }

    push_left_brace(kwargs = {}) {
        this.parent.replace(this, new LatexBrace(this));
        return this;
    }

    push_big_operator_via_command(operator, kwargs = {}) {
        const caret = new LatexCommand(operator, kwargs);
        this.parent.replace(this, new LatexBigOperatorViaCommand([caret]));
        return caret;
    }

    push_big_operator(operator, kwargs = {}) {
        const caret = new LatexCommand(operator, kwargs);
        this.parent.replace(this, new LatexBigOperator([caret]));
        return caret;
    }

    push_quantifier(operator, kwargs = {}) {
        const caret = new LatexCommand(operator, kwargs);
        this.parent.replace(this, new LatexQuantifier([caret]));
        return caret;
    }

    get text() {
        return '';
    }

    is_space() {
        return true;
    }

    is_text() {
        return this instanceof LatexCaret;
    }
}

class LatexText extends LatexNode {
    get is_LatexText() { return true; }

    constructor(text, kwargs = {}, parent = null) {
        super({ ...(kwargs || {}), text }, parent);
    }

    strFormat() {
        return this.text;
    }

    push_token(word, kwargs = {}) {
        if (kwargs.start_idx === this.end_idx) {
            if (isAlpha(word) && isAlpha(this.text)) {
                this.text += word;
                return this;
            }
            const neu = new LatexText(word, kwargs);
            this.parent.replace(this, new LatexArgsNullSeparated([this, neu]));
            return neu;
        }
        return super.push_token(word, kwargs);
    }

    static match_left_parenthesis(arg) {
        if (arg instanceof LatexText && arg.parent instanceof LatexLeftRight)
            return false;
        return arg instanceof LatexText && arg.text === '(' && !(arg.parent instanceof LatexParenthesisGroup && last(arg.parent.args) instanceof LatexText && last(arg.parent.args).text === ')');
    }

    static match_left_bracket(arg) {
        if (arg instanceof LatexText && arg.parent instanceof LatexLeftRight)
            return false;
        return arg instanceof LatexText && arg.text === '[' && !(arg.parent instanceof LatexBracketGroup && last(arg.parent.args) instanceof LatexText && last(arg.parent.args).text === ']');
    }

    push_delimiter(delimiter, _kwargs = {}) {
        if (delimiter === ')') {
            const left = this.search_tagBegin(LatexText.match_left_parenthesis, LatexParenthesisGroup);
            if (!(left instanceof LatexText && left.text === '('))
                throw new Error('unmatch ) command detected!');
            if (left.parent !== this.parent)
                throw new Error('unmatch ) command detected!');
            return this.parent.unwrapped();
        }
        if (delimiter === ']') {
            const left = this.search_tagBegin(LatexText.match_left_bracket, LatexBracketGroup);
            if (!(left instanceof LatexText && left.text === '['))
                throw new Error('unmatch ] command detected!');
            if (left.parent !== this.parent)
                throw new Error('unmatch ] command detected!');
            return this.parent.unwrapped();
        }
    }

    is_space() {
        return !this.text;
    }

    is_text() {
        return true;
    }
}

class LatexCommand extends LatexNode {
    constructor(text, kwargs = {}, parent = null) {
        super({ ...(kwargs || {}), text }, parent);
    }

    strFormat() {
        return this.text;
    }

    is_hline() {
        return this.text === '\\hline';
    }

    is_space() {
        return spaces.includes(this.text);
    }

    is_text() {
        return this.is_space();
    }
}

class LatexNumber extends LatexNode {
    constructor(text, kwargs = {}, parent = null) {
        super({ ...(kwargs || {}), text }, parent);
    }

    strFormat() {
        return this.text;
    }

    push_token(word, kwargs = {}) {
        if (isDigit(word)) {
            this.text += word;
            return this;
        }
        const neu = new LatexText(word, kwargs);
        if (kwargs.start_idx === this.end_idx) {
            if (this.parent instanceof LatexArgsNullSeparated)
                this.parent.push(neu);
            else
                this.parent.replace(this, new LatexArgsNullSeparated([this, neu]));
        } else if (this.parent instanceof LatexArgsSpaceSeparated) {
            this.parent.push(neu);
        } else {
            this.parent.replace(this, new LatexArgsSpaceSeparated([this, neu]));
        }
        return neu;
    }
}

class LatexArgs extends LatexNode {
    get is_LatexArgs() { return true; }

    constructor(args = [], kwargs = {}, parent = null) {
        super(kwargs ?? {}, parent);
        this.args = args;
        for (const arg of args)
            arg.parent = this;
    }

    insert_token(caret, word, kwargs = {}) {
        return caret.push_token(word, kwargs);
    }

    strFormat() {
        return Array(this.args.length).fill('%s').join('');
    }

    insert_digit(caret, digit, kwargs = {}) {
        if (caret instanceof LatexCaret) {
            const neu = new LatexNumber(digit, kwargs);
            this.replace(caret, neu);
            return neu;
        }
        if (caret instanceof LatexNumber) {
            caret.text += digit;
            return caret;
        }
        const neu = new LatexNumber(digit, kwargs);
        this.replace(
            caret,
            (caret instanceof LatexCommand ? new LatexArgsSpaceSeparated([caret, neu]) : new LatexArgsNullSeparated([caret, neu])),
        );
        return neu;
    }

    insert_grouped_bar(caret, kwargs = {}) {
        let seq;
        let end;
        if ((caret instanceof LatexArgsNullSeparated || caret instanceof LatexArgsSpaceSeparated) && caret.parent === this) {
            seq = caret;
            end = seq.args.length - 1;
        } else if (caret.parent === this) {
            seq = this;
            end = seq.args.indexOf(caret);
            if (end < 0)
                return null;
        } else {
            return null;
        }
        let start = 0;
        for (let i = end; i >= 0; i--) {
            const arg = seq.args[i];
            if (arg instanceof LatexLeft || (arg instanceof LatexText && (arg.text === '(' || arg.text === '['))) {
                start = i + 1;
                break;
            }
            if (arg instanceof LatexCommand && Object.prototype.hasOwnProperty.call(input_priority, arg.text)) {
                start = i + 1;
                break;
            }
            if (arg instanceof LatexInfix) {
                start = i;
                break;
            }
        }
        const left_args = seq.args.slice(start, end + 1);
        if (!left_args.some((arg) => arg instanceof LatexText && arg.text === ','))
            return null;
        let left;
        if (left_args.length === 1)
            left = left_args[0];
        else if (seq instanceof LatexArgsSpaceSeparated)
            left = new LatexArgsSpaceSeparated(left_args);
        else
            left = new LatexArgsNullSeparated(left_args);
        const op = new LatexCommand('|', kwargs);
        const neu = new LatexCaret(kwargs);
        const infix = new LatexInfix(left, op, neu);
        seq.args.splice(start, end - start + 1, infix);
        infix.parent = seq;
        return neu;
    }

    insert_infix(caret, operator, kwargs = {}) {
        if (operator === '|') {
            const grouped = this.insert_grouped_bar(caret, kwargs);
            if (grouped != null)
                return grouped;
        }
        const tighter = right_associative_operators.has(operator)
            ? input_priority[operator] >= this.input_priority
            : input_priority[operator] > this.input_priority;
        if (tighter) {
            const op = new LatexCommand(operator, kwargs);
            const neu = new LatexCaret(kwargs);
            this.replace(caret, new LatexInfix(caret, op, neu));
            return neu;
        }
        return this.parent.insert_infix(this, operator, kwargs);
    }

    insert_tag(caret, operator, kwargs = {}) {
        return this.parent.insert_tag(this, operator, kwargs);
    }

    insert_unary_function(self, func, kwargs = {}) {
        let caret;
        let neu;
        if (self instanceof LatexCaret) {
            caret = self;
            neu = new LatexUnaryFunction(new LatexCommand(func, kwargs), self);
        } else {
            caret = new LatexCaret(kwargs);
            neu = new LatexArgsSpaceSeparated([self, new LatexUnaryFunction(new LatexCommand(func, kwargs), caret)]);
        }
        this.replace(self, neu);
        return caret;
    }

    insert_optional_unary_function(self, func, kwargs = {}) {
        let caret;
        let neu;
        if (self instanceof LatexCaret) {
            caret = self;
            neu = new LatexOptionalUnaryFunction(new LatexCommand(func, kwargs), self);
        } else {
            caret = new LatexCaret(kwargs);
            neu = new LatexArgsSpaceSeparated([self, new LatexOptionalUnaryFunction(new LatexCommand(func, kwargs), caret)]);
        }
        this.replace(self, neu);
        return caret;
    }

    insert_binary(self, operator, kwargs = {}) {
        const op = new LatexCommand(operator, kwargs);
        let caret;
        let neu;
        if (self instanceof LatexCaret) {
            caret = self;
            neu = new LatexBinary([op, caret]);
        } else {
            caret = new LatexCaret(kwargs);
            neu = new LatexBinary([op, caret]);
            neu = new LatexArgsSpaceSeparated([self, neu]);
        }
        this.replace(self, neu);
        return caret;
    }

    insert_command(caret, command, kwargs = {}) {
        const neu = new LatexCommand(command, kwargs);
        if (caret instanceof LatexCaret)
            this.replace(caret, neu);
        else if (caret instanceof LatexArgsNullSeparated)
            caret.push(neu);
        else
            this.replace(caret, new LatexArgsNullSeparated([caret, neu]));
        return neu;
    }

    insert_lt(caret, kwargs = {}) {
        return this.insert_infix(caret, '<', kwargs);
    }

    insert_gt(caret, kwargs = {}) {
        return this.insert_infix(caret, '>', kwargs);
    }

    insert_dot(caret, delimiter, kwargs = {}) {
        if (delimiter === '.' && caret instanceof LatexNumber && kwargs.start_idx === caret.end_idx) {
            const neu = new LatexCaret(kwargs);
            this.replace(caret, new LatexFloat(caret, new LatexText(delimiter, kwargs), neu));
            return neu;
        }
    }

    push_expr_with_limits(cls, operator, kwargs = {}) {
        const caret = new LatexCommand(operator, kwargs);
        const neu = new cls([caret]);
        this.parent.replace(this, new LatexArgsNullSeparated([this, neu]));
        return caret;
    }
}

class LatexFloat extends LatexArgs {
    constructor(integer, dot, fraction, parent = null, kwargs = {}) {
        super([integer, dot, fraction], kwargs, parent);
    }

    strFormat() {
        return '%s'.repeat(this.args.length);
    }

    get integer() {
        return this.args[0];
    }

    set integer(val) {
        this.args[0] = val;
    }

    dot() {
        return this.args[1];
    }

    get fraction() {
        if (this.args.length > 2)
            return this.args[2];
    }

    set fraction(val) {
        this.args[2] = val;
        val.parent = this;
    }

    _fraction_complete() {
        return this.args[2] instanceof LatexNumber;
    }

    _demote_projection_dot() {
        const parent = this.parent;
        const [integer, dot] = this.args;
        const seq = new LatexArgsNullSeparated([integer, dot]);
        parent.replace(this, seq);
        return seq;
    }

    insert_token(caret, word, kwargs = {}) {
        if (isDigit(word)) {
            if (caret instanceof LatexCaret) {
                caret = new LatexNumber(word, kwargs);
                this.fraction = caret;
            } else if (caret instanceof LatexNumber) {
                caret.text += word;
            }
            return caret;
        }
        if (!this._fraction_complete()) {
            const seq = this._demote_projection_dot();
            return seq.insert_token(seq, word, kwargs);
        }
        return this.parent.insert_token(this, word, kwargs);
    }

    insert_left_brace(caret, kwargs = {}) {
        if (!this._fraction_complete()) {
            const seq = this._demote_projection_dot();
            return seq.insert_left_brace(seq, kwargs);
        }
        return this.parent.insert_left_brace(this, kwargs);
    }

    insert_infix(caret, operator, kwargs = {}) {
        if (!this._fraction_complete()) {
            const seq = this._demote_projection_dot();
            return seq.insert_infix(seq, operator, kwargs);
        }
        return this.parent.insert_infix(this, operator, kwargs);
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        if (!this._fraction_complete()) {
            const seq = this._demote_projection_dot();
            return seq.insert_delimiter(seq, delimiter, kwargs);
        }
        return this.parent.insert_delimiter(this, delimiter, kwargs);
    }

    insert_comma(caret, kwargs = {}) {
        if (!this._fraction_complete()) {
            const seq = this._demote_projection_dot();
            return seq.insert_comma(seq, kwargs);
        }
        return this.parent.insert_comma(this, kwargs);
    }

    insert_command(caret, command, kwargs = {}) {
        if (!this._fraction_complete()) {
            const seq = this._demote_projection_dot();
            return seq.insert_command(seq, command, kwargs);
        }
        return this.parent.insert_command(this, command, kwargs);
    }

    push_big_operator(operator, kwargs = {}) {
        return LatexNumber.prototype.push_big_operator.call(this, operator, kwargs);
    }
}

class LatexUnary extends LatexArgs {
    constructor(arg, parent = null) {
        super([arg], {}, parent);
    }

    get arg() {
        return this.args[0];
    }

    set arg(arg) {
        this.args[0] = arg;
        arg.parent = this;
    }
}

class LatexPairedGroup extends Closable(LatexUnary) {
    get input_priority() {
        return 0;
    }
}

class LatexBrace extends LatexPairedGroup {
    strFormat() {
        if (this.is_closed)
            return '{%s}';
        return '{%s';
    }

    push_right_brace(kwargs = {}) {
        if (this.is_closed)
            return this.parent.push_right_brace(kwargs);
        this.is_closed = true;
        if (this.parent instanceof LatexEnd)
            return this.parent.close(kwargs);
        return this;
    }

    insert_comma(caret, kwargs = {}) {
        const comma = new LatexText(',', kwargs);
        const neu = new LatexCaret(kwargs);
        if (caret instanceof LatexArgsNullSeparated) {
            this.arg.push(comma);
            this.arg.push(neu);
        } else {
            this.arg = new LatexArgsNullSeparated([caret, comma, neu]);
        }
        return neu;
    }

    insert_semicolon(caret, kwargs = {}) {
        const comma = new LatexText(';', kwargs);
        const neu = new LatexCaret(kwargs);
        if (caret instanceof LatexArgsNullSeparated) {
            this.arg.push(comma);
            this.arg.push(neu);
        } else {
            this.arg = new LatexArgsNullSeparated([caret, comma, neu]);
        }
        return neu;
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        const dotted = this.insert_dot(caret, delimiter, kwargs);
        if (dotted)
            return dotted;
        const neu = new LatexText(delimiter, kwargs);
        if (this.arg instanceof LatexArgsNullSeparated)
            this.arg.push(neu);
        else if (caret instanceof LatexCaret)
            this.replace(caret, neu);
        else
            this.replace(caret, new LatexArgsNullSeparated([caret, neu]));
        return neu;
    }

    insert_big_operator(caret, operator, kwargs = {}) {
        if (caret instanceof LatexCaret)
            return caret.push_big_operator(operator, kwargs);
        const cmd = new LatexCommand(operator, kwargs);
        const neu = new LatexBigOperator([cmd]);
        if (this.arg instanceof LatexArgsNullSeparated)
            this.arg.push(neu);
        else
            this.arg = new LatexArgsNullSeparated([this.arg, neu]);
        return cmd;
    }

    insert_quantifier(caret, operator, kwargs = {}) {
        if (caret instanceof LatexCaret)
            return caret.push_quantifier(operator, kwargs);
        const cmd = new LatexCommand(operator, kwargs);
        const neu = new LatexQuantifier([cmd]);
        if (this.arg instanceof LatexArgsNullSeparated)
            this.arg.push(neu);
        else
            this.arg = new LatexArgsNullSeparated([this.arg, neu]);
        return cmd;
    }

    insert_big_operator_via_command(caret, operator, kwargs = {}) {
        if (caret instanceof LatexCaret)
            return caret.push_big_operator_via_command(operator, kwargs);
        const cmd = new LatexCommand(operator, kwargs);
        const neu = new LatexBigOperatorViaCommand([cmd]);
        if (this.arg instanceof LatexArgsNullSeparated)
            this.arg.push(neu);
        else
            this.arg = new LatexArgsNullSeparated([this.arg, neu]);
        return cmd;
    }

    insert_infix(caret, operator, kwargs = {}) {
        if (operator === '*' && caret instanceof LatexText && starred_commands.includes(caret.text) && kwargs.start_idx === caret.end_idx && this.parent instanceof LatexBeginEnd) {
            caret.text += '*';
            return caret;
        }
        return super.insert_infix(caret, operator, kwargs);
    }

    is_text() {
        return this.arg.is_text();
    }
}

class LatexBracketGroup extends LatexArgs {
    get left() {
        return this.args[0];
    }

    get right() {
        return last(this.args);
    }

    get children() {
        return this.args.slice(1, -1);
    }

    unwrapped() {
        const ancestor = this.parent;
        if ((ancestor instanceof LatexArgsNullSeparated || ancestor instanceof LatexArgsSpaceSeparated || ancestor instanceof LatexInfix) && ancestor.args.length === 1)
            ancestor.parent.replace(ancestor, ancestor.args[0]);
        return this;
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        const punct = last(this.args);
        if (delimiter === ']' && !(punct instanceof LatexText && punct.text === ']')) {
            this.push(new LatexText(']', kwargs));
            return this;
        }
        return this.parent.insert_delimiter(this, delimiter, kwargs);
    }
}

class LatexLeftRight extends LatexArgs {
    get input_priority() {
        return 0;
    }

    static paired_delimiters = [
        '<', '>',
        '(', ')',
        '[', ']',
        '\\{', '\\}',
        ...paired_commands,
    ];

    static single_delimiters = [
        '.',
        '|',
        '\\|',
        '\\\\',
        '/',
        '\\uparrow',
        '\\Uparrow',
        '\\downarrow',
        '\\Downarrow',
        '\\updownarrow',
        '\\Updownarrow',
    ];

    static get delimiters() {
        return this.paired_delimiters.concat(this.single_delimiters);
    }

    static get left_delimiters() {
        return this.paired_delimiters.filter((_, i) => i % 2 === 0);
    }

    static get right_delimiters() {
        return this.paired_delimiters.filter((_, i) => i % 2 === 1);
    }

    get operator() {
        return this.args[0];
    }

    insert_unary(self, func, kwargs = {}) {
        const parent = this.parent;
        const caret = new LatexCaret(kwargs);
        let neu = func(caret);
        neu = new LatexArgsNullSeparated([this, neu]);
        parent.replace(this, neu);
        return caret;
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        if (!(caret instanceof LatexCaret))
            throw new Error('delimiter caret');
        if (!this.constructor.delimiters.includes(delimiter))
            throw new Error('delimiter ' + delimiter);
        const neu = new LatexText(delimiter, kwargs);
        this.replace(caret, neu);
        return this;
    }

    insert_lt(caret, kwargs = {}) {
        if (!(caret instanceof LatexCaret))
            throw new Error('lt caret');
        const neu = new LatexText('<', kwargs);
        this.replace(caret, neu);
        return this;
    }

    insert_gt(caret, kwargs = {}) {
        if (!(caret instanceof LatexCaret))
            throw new Error('gt caret');
        const neu = new LatexText('>', kwargs);
        this.replace(caret, neu);
        return this;
    }

    insert_command(caret, command, kwargs = {}) {
        if (!(caret instanceof LatexCaret))
            throw new Error('command caret');
        if (!this.constructor.delimiters.includes(command))
            throw new Error('command ' + command);
        const neu = new LatexCommand(command, kwargs);
        this.replace(caret, neu);
        return this;
    }

    insert_left_brace(caret, kwargs = {}) {
        if (this.parent instanceof LatexArgsNullSeparated) {
            caret = new LatexCaret(kwargs);
            this.parent.push(new LatexBrace(caret));
            return caret;
        }
        return caret.push_left_brace(kwargs);
    }
}

class LatexLeft extends LatexLeftRight {
    get is_LatexLeft() { return true; }

    has_unmatched_left() {
        return true;
    }

    push_big_operator(operator, kwargs = {}) {
        return this.push_expr_with_limits(LatexBigOperator, operator, kwargs);
    }

    push_big_operator_via_command(operator, kwargs = {}) {
        return this.push_expr_with_limits(LatexBigOperatorViaCommand, operator, kwargs);
    }

    push_quantifier(operator, kwargs = {}) {
        return this.push_expr_with_limits(LatexQuantifier, operator, kwargs);
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        if (this.constructor.right_delimiters.includes(delimiter)) {
            const right = new LatexRight(this.args);
            this.parent.replace(this, right);
            return right.insert_delimiter(caret, delimiter, kwargs);
        }
        return super.insert_delimiter(caret, delimiter, kwargs);
    }
}

class LatexRight extends LatexLeftRight {
    get reversed_operator() {
        const op = this.operator.text;
        return group_operators[op] ?? op;
    }

    match_LatexLeft(arg) {
        const reversed_operator = this.reversed_operator;
        return arg instanceof LatexLeft && arg.operator.text === reversed_operator && !(arg.parent instanceof LatexSizingGroup && last(arg.parent.args) instanceof LatexRight);
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        super.insert_delimiter(caret, delimiter, kwargs);
        const left = this.search_tagBegin((arg) => this.match_LatexLeft(arg), LatexSizingGroup);
        if (!(left instanceof LatexLeft))
            throw new Error(`unmatch ${this.operator} command detected!`);
        if (left.parent !== this.parent)
            throw new Error(`unmatch ${this.operator} command detected!`);
        return this.parent.unwrapped();
    }

    insert_lt(caret, kwargs = {}) {
        super.insert_lt(caret, kwargs);
        const left = this.search_tagBegin((arg) => this.match_LatexLeft(arg), LatexSizingGroup);
        if (!(left instanceof LatexLeft))
            throw new Error(`unmatch ${this.operator} command detected!`);
        if (left.parent !== this.parent)
            throw new Error(`unmatch ${this.operator} command detected!`);
        return this.parent;
    }

    insert_gt(caret, kwargs = {}) {
        super.insert_gt(caret, kwargs);
        const left = this.search_tagBegin((arg) => this.match_LatexLeft(arg), LatexSizingGroup);
        if (!(left instanceof LatexLeft))
            throw new Error(`unmatch ${this.operator} command detected!`);
        if (left.parent !== this.parent)
            throw new Error(`unmatch ${this.operator} command detected!`);
        return this.parent;
    }

    insert_command(caret, command, kwargs = {}) {
        super.insert_command(caret, command, kwargs);
        const left = this.search_tagBegin((arg) => this.match_LatexLeft(arg), LatexSizingGroup);
        if (!(left instanceof LatexLeft))
            throw new Error(`unmatch ${this.operator} command detected!`);
        if (left.parent !== this.parent)
            throw new Error(`unmatch ${this.operator} command detected!`);
        return this.parent.unwrapped();
    }
}

class LatexBeginEnd extends LatexUnary {
    insert_unary(self, func, kwargs = {}) {
        const parent = this.parent;
        const caret = new LatexCaret(kwargs);
        let neu = func(caret);
        neu = new LatexArgsNullSeparated([this, neu]);
        parent.replace(this, neu);
        return caret;
    }

    insert_command(caret, command, kwargs = {}) {
        if (!(caret instanceof LatexCaret))
            throw new Error('begin command caret');
        const neu = new LatexCommand(command, kwargs);
        this.replace(caret, neu);
        return this;
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        if (!(caret instanceof LatexBrace))
            throw new Error('begin delimiter');
        return this.parent.insert_delimiter(this, delimiter, kwargs);
    }
}

class LatexBegin extends LatexBeginEnd {
    strFormat() {
        return '\\begin%s';
    }

    static match_LatexBegin(arg) {
        return arg instanceof LatexBegin && !(arg.parent instanceof LatexEnvironment && last(arg.parent.args) instanceof LatexEnd);
    }

    insert_left_brace(caret, kwargs = {}) {
        if (caret instanceof LatexCaret) {
            this.replace(caret, new LatexBrace(caret));
            return caret;
        }
        return this.parent.insert_left_brace(this, kwargs);
    }

    insert_digit(caret, digit, kwargs = {}) {
        if (caret instanceof LatexCaret || caret instanceof LatexNumber)
            return super.insert_digit(caret, digit, kwargs);
        return this.parent.insert_digit(this, digit, kwargs);
    }

    insert_unary_function(self, func, kwargs = {}) {
        return this.parent.insert_unary_function(this, func, kwargs);
    }

    insert_infix(caret, operator, kwargs = {}) {
        caret = new LatexCaret(kwargs);
        const op = new LatexCommand(operator, kwargs);
        const neu = new LatexCaret(kwargs);
        this.parent.replace(this, new LatexArgsSpaceSeparated([this, new LatexInfix(caret, op, neu)]));
        return neu;
    }
}

class LatexEnd extends LatexBeginEnd {
    strFormat() {
        return '\\end%s';
    }

    close(_kwargs = {}) {
        const begin = this.search_tagBegin(LatexBegin.match_LatexBegin, LatexEnvironment);
        if (!(begin instanceof LatexBegin))
            throw new Error('unmatch \\begin command detected!');
        if (begin.parent !== this.parent)
            throw new Error('unmatch \\begin command detected!');
        return this.parent.unwrapped();
    }
}

class LatexSizingGroup extends LatexArgs {
    has_unmatched_left() {
        return false;
    }

    get left() {
        return this.args[0];
    }

    get right() {
        return last(this.args);
    }

    get children() {
        return this.args.slice(1, -1);
    }

    unwrapped() {
        const ancestor = this.parent;
        if ((ancestor instanceof LatexArgsNullSeparated || ancestor instanceof LatexArgsSpaceSeparated) && ancestor.args.length === 1)
            ancestor.parent.replace(ancestor, ancestor.args[0]);
        return this;
    }

    push_big_operator(operator, kwargs = {}) {
        return LatexLeft.prototype.push_big_operator.call(this, operator, kwargs);
    }

    push_big_operator_via_command(operator, kwargs = {}) {
        return LatexLeft.prototype.push_big_operator_via_command.call(this, operator, kwargs);
    }
}

class LatexEnvironment extends LatexArgs {
    get begin() {
        return this.args[0];
    }

    get end() {
        return last(this.args);
    }

    get children() {
        return this.args.slice(1, -1);
    }

    unwrapped() {
        return LatexSizingGroup.prototype.unwrapped.call(this);
    }
}

class LatexParenthesisGroup extends LatexArgs {
    get left() {
        return this.args[0];
    }

    get right() {
        return last(this.args);
    }

    get children() {
        return this.args.slice(1, -1);
    }

    unwrapped() {
        const ancestor = this.parent;
        if ((ancestor instanceof LatexArgsNullSeparated || ancestor instanceof LatexArgsSpaceSeparated) && ancestor.args.length === 1)
            ancestor.parent.replace(ancestor, ancestor.args[0]);
        return this;
    }

    push_big_operator(operator, kwargs = {}) {
        return LatexLeft.prototype.push_big_operator.call(this, operator, kwargs);
    }

    push_big_operator_via_command(operator, kwargs = {}) {
        return LatexLeft.prototype.push_big_operator_via_command.call(this, operator, kwargs);
    }
}

class LatexNot extends LatexUnary {
    get input_priority() {
        return 40;
    }

    strFormat() {
        return '\\not%s';
    }

    insert_infix(caret, operator, kwargs = {}) {
        if (!(caret instanceof LatexCaret))
            throw new Error('not infix caret');
        const op = new LatexCommand(operator, kwargs);
        this.replace(caret, op);
        const parent = this.parent;
        const [lhs, oldOp] = parent.args.splice(-2, 2);
        const neu = new LatexCaret(kwargs);
        parent.push(new LatexInfix(lhs, oldOp, neu));
        if (parent.args.length === 1)
            parent.parent.replace(parent, parent.args[0]);
        return neu;
    }
}

class LatexUnaryFunction extends LatexArgs {
    constructor(operator, arg, parent = null, kwargs = {}) {
        super([operator, arg], kwargs, parent);
    }

    get input_priority() {
        return 72;
    }

    get operator() {
        return this.args[0];
    }

    get arg() {
        return this.args[1];
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        return this.parent.insert_delimiter(this, delimiter, kwargs);
    }

    unboxed() {
        if (this.operator instanceof LatexCommand && !unary_math_functions.includes(this.operator.text))
            return this.arg;
    }

    insert_digit(caret, digit, kwargs = {}) {
        if (caret instanceof LatexCaret || caret instanceof LatexNumber)
            return super.insert_digit(caret, digit, kwargs);
        return this.parent.insert_digit(this, digit, kwargs);
    }

    is_text() {
        return this.operator.text === '\\text' || this.operator.text === '\\textbf';
    }

    mathbb_operator_letter() {
        if (!(this.operator instanceof LatexCommand && this.operator.text === '\\mathbb'))
            return null;
        let arg = this.arg;
        if (arg instanceof LatexBrace)
            arg = arg.arg;
        if (arg instanceof LatexText && (arg.text === 'P' || arg.text === 'E'))
            return arg.text;
        return null;
    }

    insert_infix(caret, operator, kwargs = {}) {
        if (operator === '_' && this.mathbb_operator_letter() && !(this.parent instanceof LatexBigOperator)) {
            const parent = this.parent;
            const big = new LatexBigOperator([this]);
            parent.replace(this, big);
            return big.insert_infix(this, operator, kwargs);
        }
        return super.insert_infix(caret, operator, kwargs);
    }
}

class LatexOptionalUnaryFunction extends LatexArgs {
    constructor(operator, arg, parent = null, kwargs = {}) {
        super([operator, arg], kwargs, parent);
    }

    get input_priority() {
        return 72;
    }

    get operator() {
        return this.args[0];
    }

    get optional_arg() {
        if (this.args.length === 3)
            return this.args[1];
    }

    get arg() {
        return last(this.args);
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        if (caret instanceof LatexCaret && this.args.length === 2 && delimiter === '[') {
            this.replace(caret, new LatexBracketGroup([new LatexText('[', kwargs), caret]));
            return caret;
        }
        return this.parent.insert_delimiter(this, delimiter, kwargs);
    }

    insert_left_brace(caret, kwargs = {}) {
        if (this.args.length === 2) {
            if (caret instanceof LatexBracketGroup) {
                caret = new LatexCaret(kwargs);
                this.push(new LatexBrace(caret));
                return caret;
            }
            if (caret instanceof LatexCaret)
                return caret.push_left_brace(kwargs);
        }
        return this.parent.insert_left_brace(this, kwargs);
    }
}

class LatexUnaryOperator extends LatexArgs {
    constructor(operator, arg, parent = null, kwargs = {}) {
        super([operator, arg], kwargs, parent);
    }

    get operator() {
        return this.args[0];
    }

    get input_priority() {
        return input_priority[this.operator.text];
    }

    get arg() {
        return this.args[1];
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        if (caret instanceof LatexCaret) {
            const neu = new LatexText(delimiter, kwargs);
            this.replace(caret, neu);
            return neu;
        }
        return this.parent.insert_delimiter(this, delimiter, kwargs);
    }

    insert_token(caret, word, kwargs = {}) {
        if (
            this.operator instanceof LatexText && this.operator.text === '@'
            && caret instanceof LatexText
            && isAlpha(caret.text.slice(0, 1))
            && isAlpha(word.slice(0, 1))
            && kwargs.start_idx === caret.end_idx
        ) {
            caret.text += word;
            return caret;
        }
        if (this.input_priority > 65 && !(caret instanceof LatexCaret))
            return this.parent.insert_token(this, word, kwargs);
        return caret.push_token(word, kwargs);
    }
}

class LatexArgsNullSeparated extends LatexArgs {
    get input_priority() {
        if (this.args.some((arg) => arg.has_unmatched_left()) || this.inside_unmatched_left())
            return 0;
        const arg = this.args[0];
        if (arg instanceof LatexBegin)
            return 0;
        if ((arg instanceof LatexText && isAlpha(arg.text))
            || arg instanceof LatexNumber
            || (arg instanceof LatexCommand && spaces.includes(arg.text))
            || arg instanceof LatexParenthesisGroup || arg instanceof LatexSizingGroup || arg instanceof LatexBrace)
            return 72;
        return 5;
    }

    strFormat() {
        return Array(this.args.length).fill('%s').join('');
    }

    insert_token(caret, word, kwargs = {}) {
        if (caret instanceof LatexText && caret.end_idx && kwargs.start_idx && isAlpha(caret.text) && isAlpha(word)) {
            caret.text += word;
            return caret;
        }
        const neu = new LatexText(word, kwargs);
        if (caret instanceof LatexCaret)
            this.replace(caret, neu);
        else
            this.push(neu);
        return neu;
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        const neu = new LatexText(delimiter, kwargs);
        this.push(neu);
        const closed = neu.push_delimiter(delimiter, kwargs);
        if (closed)
            return closed;
        return neu;
    }

    insert_comma(caret, kwargs = {}) {
        const comma = new LatexText(',', kwargs);
        const neu = new LatexCaret(kwargs);
        this.push(comma);
        this.push(neu);
        return neu;
    }

    insert_semicolon(caret, kwargs = {}) {
        const comma = new LatexText(';', kwargs);
        const neu = new LatexCaret(kwargs);
        this.push(comma);
        this.push(neu);
        return neu;
    }

    insert_command(caret, command, kwargs = {}) {
        const neu = new LatexCommand(command, kwargs);
        if (caret instanceof LatexCaret)
            this.replace(caret, neu);
        else
            this.push(neu);
        return neu;
    }

    insert_infix(caret, operator, kwargs = {}) {
        if (operator === '|') {
            const grouped = this.insert_grouped_bar(caret, kwargs);
            if (grouped != null)
                return grouped;
        }
        if (input_priority[operator] > this.input_priority && this.args.length > 2) {
            let offset = 0;
            if (operator === '\\\\') {
                offset += 1;
                let array = this.args[0];
                if (array instanceof LatexBegin && (array = array.arg) instanceof LatexBrace && (array = array.arg) instanceof LatexText && array.text === 'array') {
                    const rcl = this.args[1];
                    if (rcl instanceof LatexBrace && rcl.arg instanceof LatexText && /^[rcl]+$/.test(rcl.arg.text))
                        offset += 1;
                }
            } else {
                const arg = this.args[0];
                if (arg instanceof LatexLeft || (arg instanceof LatexText && (arg.text === '(' || arg.text === ']')))
                    offset += 1;
            }
            if (offset) {
                caret = new LatexArgsNullSeparated(this.args.slice(offset));
                this.args.splice(offset);
                this.push(caret);
            }
        }
        return super.insert_infix(caret, operator, kwargs);
    }

    insert_big_operator(caret, operator, kwargs = {}) {
        const cmd = new LatexCommand(operator, kwargs);
        this.push(new LatexBigOperator([cmd]));
        return cmd;
    }

    insert_unary(self, func, kwargs = {}) {
        let caret;
        let neu;
        if (self instanceof LatexCaret) {
            caret = self;
            neu = func(caret);
            this.replace(self, neu);
        } else {
            const parent = this.parent;
            caret = new LatexCaret(kwargs);
            neu = func(caret);
            neu = new LatexArgsSpaceSeparated([this, neu]);
            parent.replace(this, neu);
        }
        return caret;
    }

    adjustment(group, index) {
        if (this.args.length === 1) {
            const first = this.args[0];
            this.parent.replace(this, first);
            if (first instanceof LatexInfix)
                first.adjustment(null, index);
        }
    }

    insert_digit(caret, digit, kwargs = {}) {
        if (caret instanceof LatexCaret || caret instanceof LatexNumber)
            return LatexArgs.prototype.insert_digit.call(this, caret, digit, kwargs);
        caret = new LatexNumber(digit, kwargs);
        this.push(caret);
        if (this.args.length > 2) {
            const comma = this.args[this.args.length - 2];
            const infix = this.args[this.args.length - 3];
            if (comma instanceof LatexText && comma.text === ',' && infix instanceof LatexInfix && infix.right instanceof LatexNumber) {
                const left = infix.right;
                infix.replace(left, new LatexArgsNullSeparated([left, comma, caret]));
                this.args.splice(-2, 2);
            }
        }
        return caret;
    }

    filter_space() {
        const args = this.args.filter((arg) => !arg.is_space());
        if (args.length && args[args.length - 1] instanceof LatexText && args[args.length - 1].text === '.')
            args.pop();
        return new LatexArgsNullSeparated(args);
    }

    is_hline() {
        const filtered = this.filter_space();
        return filtered.args.length === 1 && filtered.args[0].is_hline();
    }

    is_text() {
        return this.args.every((arg) => arg.is_text());
    }
}

class LatexArgsSpaceSeparated extends LatexArgs {
    get input_priority() {
        if (this.args.some((arg) => arg.has_unmatched_left()) || this.inside_unmatched_left())
            return 0;
        return 72;
    }

    strFormat() {
        return Array(this.args.length).fill('%s').join(' ');
    }

    insert_left_brace(caret, kwargs = {}) {
        if (caret instanceof LatexInfix) {
            caret = new LatexCaret(kwargs);
            this.push(new LatexBrace(caret));
            return caret;
        }
        return super.insert_left_brace(caret, kwargs);
    }

    insert_infix(caret, operator, kwargs = {}) {
        if (this.args[0] instanceof LatexBegin) {
            const op = new LatexCommand(operator, kwargs);
            const neu = new LatexCaret(kwargs);
            this.replace(caret, new LatexInfix(caret, op, neu));
            return neu;
        }
        return super.insert_infix(caret, operator, kwargs);
    }

    insert_unary(self, func, kwargs = {}) {
        let caret;
        if (self instanceof LatexCaret) {
            caret = self;
            this.replace(self, func(caret));
        } else {
            caret = new LatexCaret(kwargs);
            this.push(func(caret));
        }
        return caret;
    }

    insert_token(caret, word, kwargs = {}) {
        return LatexArgsNullSeparated.prototype.insert_token.call(this, caret, word, kwargs);
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        return LatexArgsNullSeparated.prototype.insert_delimiter.call(this, caret, delimiter, kwargs);
    }

    insert_comma(caret, kwargs = {}) {
        return LatexArgsNullSeparated.prototype.insert_comma.call(this, caret, kwargs);
    }

    insert_big_operator(caret, operator, kwargs = {}) {
        return LatexArgsNullSeparated.prototype.insert_big_operator.call(this, caret, operator, kwargs);
    }

    insert_digit(caret, digit, kwargs = {}) {
        return LatexArgsNullSeparated.prototype.insert_digit.call(this, caret, digit, kwargs);
    }

    filter_space() {
        return LatexArgsNullSeparated.prototype.filter_space.call(this);
    }

    is_hline() {
        return LatexArgsNullSeparated.prototype.is_hline.call(this);
    }

    is_text() {
        return LatexArgsNullSeparated.prototype.is_text.call(this);
    }
}

class LatexInfix extends LatexArgs {
    constructor(left, operator, right, parent = null, kwargs = {}) {
        if (!(operator instanceof LatexCommand || operator instanceof LatexNot))
            throw new Error('infix operator');
        super([left, operator, right], kwargs, parent);
    }

    get input_priority() {
        let op = this.operator;
        if (op instanceof LatexNot)
            op = op.arg;
        return input_priority[op.text];
    }

    get left() {
        return this.args[0];
    }

    get operator() {
        return this.args[1];
    }

    get right() {
        if (this.args.length > 2)
            return this.args[2];
    }

    is_operator(...ch) {
        return this.operator instanceof LatexCommand && ch.includes(this.operator.text);
    }

    get is_subscript() {
        return this.is_operator('_');
    }

    get is_ampersand() {
        return this.is_operator('&');
    }

    get is_supscript() {
        return this.is_operator('^');
    }

    strFormat() {
        const op = this.is_subscript ? '' : ' ';
        return Array(this.args.length).fill('%s').join(op);
    }

    _script_base() {
        let node = this;
        while (node instanceof LatexInfix && (node.is_subscript || node.is_supscript))
            node = node.left;
        return node;
    }

    _extends_integral() {
        const base = this._script_base();
        return base instanceof LatexCommand && (base.text === '\\int' || base.text === '∫');
    }

    insert_limit_modifier(caret, operator, kwargs = {}) {
        if (this.parent instanceof LatexBigOperator && this.parent.args[0] === this)
            return this.parent.insert_limit_modifier(this, operator, kwargs);
        if (this.parent instanceof LatexInfix)
            return this.parent.insert_limit_modifier(this, operator, kwargs);
        return this.parent.insert_limit_modifier(this, operator, kwargs);
    }

    insert_token(caret, word, kwargs = {}) {
        if ((this.is_subscript || this.is_supscript) && this.parent instanceof LatexOperatorWithLimits && this.parent.parent.args.length === 1) {
            caret = new LatexCaret(kwargs);
            this.parent.parent.push(caret);
        } else if (
            this.is_supscript
            && this._extends_integral()
            && this.parent instanceof LatexBigOperator
            && this.parent.args.length === 1
            && this.parent.args[0] === this
            && !(caret instanceof LatexCaret)
        ) {
            caret = new LatexCaret(kwargs);
            this.parent.push(caret);
            return caret.push_token(word, kwargs);
        }
        return caret.push_token(word, kwargs);
    }

    insert_unary(self, func, kwargs = {}) {
        if (this.parent instanceof LatexBigOperator && this.parent.args.length === 1 && this.parent.args[0] === this) {
            const caret = new LatexCaret(kwargs);
            this.parent.push(caret);
            return caret.parent.insert_unary(caret, func, kwargs);
        }
        if ((this.parent instanceof LatexInfix && this.parent.parent instanceof LatexOperatorWithLimits) || this.parent instanceof LatexOperatorWithLimits)
            return this.parent.insert_unary(this, func, kwargs);
        return super.insert_unary(self, func, kwargs);
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        const dotted = this.insert_dot(caret, delimiter, kwargs);
        if (dotted)
            return dotted;
        if (caret instanceof LatexCaret) {
            const neu = new LatexText(delimiter, kwargs);
            this.replace(caret, neu);
            return neu;
        }
        if ('()[]'.includes(delimiter)) {
            const neu = new LatexText(delimiter, kwargs);
            if (caret instanceof LatexArgsNullSeparated || caret instanceof LatexArgsSpaceSeparated) {
                caret.push(neu);
                return neu;
            }
            this.replace(caret, new LatexArgsNullSeparated([caret, neu]));
            const closed = neu.push_delimiter(delimiter, kwargs);
            if (closed)
                return closed;
            return neu;
        }
        if (this.is_ampersand) {
            const neu = new LatexText(delimiter, kwargs);
            this.replace(caret, new LatexArgsNullSeparated([caret, neu]));
            return neu;
        }
        return this.parent.insert_delimiter(this, delimiter, kwargs);
    }

    insert_big_operator_via_command(caret, operator, kwargs = {}) {
        if ((this.is_subscript || this.is_supscript) && !(caret instanceof LatexCaret))
            return this.parent.insert_big_operator_via_command(this, operator, kwargs);
        return super.insert_big_operator_via_command(caret, operator, kwargs);
    }

    insert_big_operator(caret, operator, kwargs = {}) {
        if (this.parent instanceof LatexOperatorWithLimits && caret instanceof LatexBrace)
            return this.parent.insert_big_operator(this, operator, kwargs);
        if (caret instanceof LatexCaret)
            return caret.push_big_operator(operator, kwargs);
        if (this.parent instanceof LatexArgsNullSeparated || this.parent instanceof LatexArgsSpaceSeparated)
            return this.parent.insert_big_operator(this, operator, kwargs);
        if ((this.is_subscript || this.is_supscript) && !(caret instanceof LatexCaret))
            return this.parent.insert_big_operator(this, operator, kwargs);
        return caret.push_big_operator(operator, kwargs);
    }

    insert_left_brace(caret, kwargs = {}) {
        if (!(caret instanceof LatexCaret)) {
            if (this.parent instanceof LatexBrace && this.is_subscript) {
                caret = new LatexCaret(kwargs);
                this.parent.replace(this, new LatexArgsSpaceSeparated([this, new LatexBrace(caret)]));
                return caret;
            }
            if (this.parent instanceof LatexArgsSpaceSeparated || this.parent instanceof LatexOperatorWithLimits)
                return this.parent.insert_left_brace(this, kwargs);
        }
        return super.insert_left_brace(caret, kwargs);
    }

    merge_infix(index) {
        while (this.args.length >= 5 && this.args[index + 2] instanceof LatexCommand && Object.prototype.hasOwnProperty.call(input_priority, this.args[index + 2].text)) {
            const infixNode = new LatexInfix(...this.args.slice(index + 1, index + 4));
            this.args.splice(index + 1, 3, infixNode);
            infixNode.parent = this;
        }
    }

    adjustment(group, index) {
        if (this.args.length === 1) {
            const arg = this.args[0];
            this.parent.replace(this, arg);
            if (arg instanceof LatexArgsNullSeparated || arg instanceof LatexArgsSpaceSeparated)
                arg.merge_infix?.(index) ?? LatexInfix.prototype.merge_infix.call(arg, index);
            else if (arg instanceof LatexInfix)
                arg.adjustment(null, index);
            if (group && (group instanceof LatexArgsNullSeparated || group instanceof LatexArgsSpaceSeparated)) {
                LatexInfix.prototype.merge_infix.call(group, index);
                let node = group;
                while (node.parent != null) {
                    const parent = node.parent;
                    if (parent instanceof LatexInfix || ((parent instanceof LatexArgsNullSeparated || parent instanceof LatexArgsSpaceSeparated) && parent.args.length === 1)) {
                        parent.adjustment(null, index);
                        node = parent;
                    } else {
                        break;
                    }
                }
            }
        } else {
            this.merge_infix(index);
        }
    }
}

// merge_infix lives on LatexInfix; Null/Space separated lists call it during adjustment.
LatexArgsNullSeparated.prototype.merge_infix = function (index) {
    LatexInfix.prototype.merge_infix.call(this, index);
};
LatexArgsSpaceSeparated.prototype.merge_infix = function (index) {
    LatexInfix.prototype.merge_infix.call(this, index);
};

class LatexTag extends LatexArgs {
    constructor(equation, operator, tagName, parent = null, kwargs = {}) {
        super([equation, operator, tagName], kwargs, parent);
    }

    get equation() {
        return this.args[0];
    }

    get operator() {
        return this.args[1];
    }

    get tagName() {
        return this.args[2];
    }

    strFormat() {
        return '%s %s%s';
    }
}

class LatexBinary extends LatexArgs {
    get input_priority() {
        return 70;
    }

    insert_token(caret, word, kwargs = {}) {
        if (!word)
            return caret;
        if (caret instanceof LatexCaret)
            return super.insert_token(caret, word, kwargs);
        if (this.args.length === 3) {
            const parent = this.parent;
            caret = new LatexText(word, kwargs);
            parent.replace(this, new LatexArgsSpaceSeparated([this, caret]));
        } else {
            caret = new LatexText(word, kwargs);
            this.push(caret);
        }
        return caret;
    }

    insert_left_brace(caret, kwargs = {}) {
        if (this.args.length === 2) {
            if (caret !== last(this.args))
                throw new Error('binary brace caret');
            if (caret instanceof LatexCaret)
                return caret.push_left_brace(kwargs);
            caret = new LatexCaret(kwargs);
            this.push(new LatexBrace(caret));
            return caret;
        }
        return this.parent.insert_left_brace(this, kwargs);
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        if (this.args.length === 3)
            return this.parent.insert_delimiter(this, delimiter, kwargs);
        const neu = new LatexText(delimiter, kwargs);
        this.push(neu);
        return neu;
    }
}

class LatexExprWithLimits extends LatexArgs {
    strFormat() {
        return Array(this.args.length).fill('%s').join(' ');
    }

    get operator() {
        return this.args[0];
    }

    get expr() {
        return this.args[1];
    }
}

class LatexBigOperatorViaCommand extends LatexExprWithLimits {
    _function_argument(caret) {
        if (caret === this.operator && caret instanceof LatexCommand && (caret.text === '\\min' || caret.text === '\\max')) {
            const group = new LatexArgsNullSeparated([]);
            this.parent.replace(this, new LatexUnaryFunction(caret, group));
            return group;
        }
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        const group = (delimiter === '(' || delimiter === '[') ? this._function_argument(caret) : null;
        if (group != null)
            return group.insert_delimiter(caret, delimiter, kwargs);
        return this.parent.insert_delimiter(this, delimiter, kwargs);
    }

    insert_unary(self, func, kwargs = {}) {
        const group = this._function_argument(self);
        if (group == null)
            return super.insert_unary(self, func, kwargs);
        const caret = new LatexCaret(kwargs);
        group.push(func(caret));
        return caret;
    }

    get input_priority() {
        return 52;
    }

    insert_limit_modifier(caret, operator, kwargs = {}) {
        if (!(caret instanceof LatexCommand))
            throw new Error('limit modifier caret');
        if (this.args.length !== 1)
            throw new Error('limit modifier args');
        const neu = new LatexCommand(operator, kwargs);
        this.replace(caret, new LatexOperatorWithLimits([caret, neu]));
        return neu;
    }
}

class LatexBigOperator extends LatexExprWithLimits {
    get input_priority() {
        let op = this.operator;
        if (op instanceof LatexOperatorWithLimits)
            op = op.args[0];
        while (op instanceof LatexInfix && (op.is_subscript || op.is_supscript))
            op = op.left;
        if (op instanceof LatexUnaryFunction && op.mathbb_operator_letter())
            return 67;
        if (op instanceof LatexCommand)
            return big_operator_priority[op.text];
        return 52;
    }

    insert_limit_modifier(caret, operator, kwargs = {}) {
        if (this.args.length !== 1)
            throw new Error('big operator limits');
        if (caret !== this.args[0])
            throw new Error('big operator limits caret');
        const neu = new LatexCommand(operator, kwargs);
        this.replace(caret, new LatexOperatorWithLimits([caret, neu]));
        return neu;
    }

    insert_big_operator(caret, operator, kwargs = {}) {
        const cmd = new LatexCommand(operator, kwargs);
        this.push(new LatexBigOperator([cmd]));
        return cmd;
    }

    _minmax_function_argument(caret) {
        if (caret === this.operator && caret instanceof LatexCommand && (caret.text === '\\min' || caret.text === '\\max')) {
            const group = new LatexArgsNullSeparated([]);
            this.parent.replace(this, new LatexUnaryFunction(caret, group));
            return group;
        }
    }

    insert_unary(self, func, kwargs = {}) {
        const group = this._minmax_function_argument(self);
        if (group == null)
            return super.insert_unary(self, func, kwargs);
        const caret = new LatexCaret(kwargs);
        group.push(func(caret));
        return caret;
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        const group = (delimiter === '(' || delimiter === '[') ? this._minmax_function_argument(caret) : null;
        if (group != null)
            return group.insert_delimiter(caret, delimiter, kwargs);
        if (this.args.length === 1 && caret === this.args[0]) {
            const neu = new LatexText(delimiter, kwargs);
            this.replace(caret, new LatexArgsSpaceSeparated([caret, neu]));
            const closed = neu.push_delimiter(delimiter, kwargs);
            if (closed)
                return closed;
            return neu;
        }
        return this.parent.insert_delimiter(this, delimiter, kwargs);
    }
}

class LatexMathOp extends LatexBigOperator {
    constructor(arg, parent = null, kwargs = {}) {
        super([arg], kwargs, parent);
    }

    strFormat() {
        if (this.args.length === 1)
            return '\\mathop%s';
        return '\\mathop%s' + Array(this.args.length - 1).fill(' %s').join('');
    }

    get input_priority() {
        return 67;
    }

    insert_limit_modifier(caret, operator, kwargs = {}) {
        if (this.args.length !== 1)
            throw new Error('mathop limits');
        const neu = new LatexCommand(operator, kwargs);
        this.replace(caret, new LatexOperatorWithLimits([caret, neu]));
        return neu;
    }
}

class LatexQuantifier extends LatexExprWithLimits {
    static superscript_letters = ['ᵐ', 'ᶠ'];
    static unicode_operators = ['∀', '∃', '∄'];

    get input_priority() {
        return 24;
    }

    accepts_superscript(caret) {
        return this.kwargs.superscript == null
            && this.args.length === 1
            && this.args[0] === caret
            && caret instanceof LatexCommand
            && LatexQuantifier.unicode_operators.includes(caret.text);
    }

    insert_superscript(caret, letter, _kwargs = {}) {
        caret.text += letter;
        this.kwargs.superscript = letter;
        return caret;
    }

    get superscript() {
        if (this.kwargs.superscript)
            return this.kwargs.superscript;
        let command = null;
        for (const node of this.dfs()) {
            if (node instanceof LatexCommand && (
                LatexQuantifier.unicode_operators.includes(node.text)
                || ['\\forall', '\\exists', '\\nexists'].includes(node.text)
                || LatexQuantifier.unicode_operators.includes(node.text.slice(0, -1))
            )) {
                command = node;
                break;
            }
        }
        if (command == null)
            return null;
        if (LatexQuantifier.superscript_letters.includes(command.text.slice(-1)))
            return command.text.slice(-1);
        const parent = command.parent;
        if (parent instanceof LatexInfix && parent.is_supscript && parent.left === command)
            return this._superscript_letter(parent.right);
        return null;
    }

    _superscript_letter(node) {
        if (node instanceof LatexUnaryFunction && node.operator instanceof LatexCommand && node.operator.text === '\\mathrm')
            return this._superscript_letter(node.arg);
        while (node instanceof LatexBrace || node instanceof LatexArgsSpaceSeparated || node instanceof LatexArgsNullSeparated) {
            const args = node.args.filter((arg) => !((arg instanceof LatexText && !arg.text) || arg instanceof LatexCaret));
            if (!args.length)
                return null;
            node = args[0];
            if (node instanceof LatexUnaryFunction && node.operator instanceof LatexCommand && node.operator.text === '\\mathrm')
                return this._superscript_letter(node.arg);
        }
        if (node instanceof LatexText && [...LatexQuantifier.superscript_letters, 'm', 'f'].includes(node.text))
            return ({ m: 'ᵐ', f: 'ᶠ' })[node.text] ?? node.text;
        return null;
    }
}

class LatexOperatorWithLimits extends LatexArgs {
    get input_priority() {
        return 24;
    }

    insert_big_operator(caret, operator, kwargs = {}) {
        return this.parent.insert_big_operator(this, operator, kwargs);
    }

    insert_left_brace(caret, kwargs = {}) {
        return this.insert_unary(caret, (arg) => new LatexBrace(arg), kwargs);
    }

    insert_unary(caret, func, kwargs = {}) {
        if (!((this.parent instanceof LatexBigOperator || this.parent instanceof LatexBigOperatorViaCommand) && this.parent.args.length === 1))
            throw new Error('limits unary parent');
        caret = new LatexCaret(kwargs);
        this.parent.push(func(caret));
        return caret;
    }
}

class LatexDocument extends LatexArgs {
    get input_priority() {
        return 0;
    }

    strFormat() {
        return Array(this.args.length).fill('%s').join('\n');
    }

    get root() {
        return this;
    }

    insert_comma(caret, kwargs = {}) {
        const comma = new LatexText(',', kwargs);
        const neu = new LatexCaret(kwargs);
        this.replace(caret, new LatexArgsNullSeparated([caret, comma, neu]));
        return neu;
    }

    insert_semicolon(caret, kwargs = {}) {
        const comma = new LatexText(';', kwargs);
        const neu = new LatexCaret(kwargs);
        this.replace(caret, new LatexArgsNullSeparated([caret, comma, neu]));
        return neu;
    }

    insert_tag(caret, operator, kwargs = {}) {
        const op = new LatexCommand(operator, kwargs);
        const neu = new LatexCaret(kwargs);
        this.replace(caret, new LatexTag(caret, op, neu));
        return neu;
    }

    insert_delimiter(caret, delimiter, kwargs = {}) {
        const dotted = this.insert_dot(caret, delimiter, kwargs);
        if (dotted)
            return dotted;
        const neu = new LatexText(delimiter, kwargs);
        if (caret instanceof LatexCaret)
            this.replace(caret, neu);
        else if (this.args.length === 1)
            this.replace(caret, new LatexArgsNullSeparated([caret, neu]));
        else
            this.push(neu);
        return neu;
    }
}

class Command extends MatchTrait(Node) {
    static ascii = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'.split('');

    parse(token, kwargs = {}) {
        const fun = lookupCase(this, token);
        if (fun)
            return fun.call(this, token, kwargs);
        return this.case_default(token, kwargs);
    }

    case_letter(token, kwargs) {
        if (this.text.length === 2 && !Command.ascii.includes(this.text[1]))
            return this.case_default(token, kwargs);
        this.text += token;
        return this;
    }

    case_space(token, kwargs) {
        if (this.text === '\\')
            this.text += ' ';
        else if (!this.text.endsWith(' '))
            return this.case_default(' ', kwargs);
        return this;
    }

    case_star(token, kwargs) {
        if (starred_command_match.has(this.text)) {
            this.text += '*';
            return this;
        }
        return this.case_default('*', kwargs);
    }

    case_symbol(token, kwargs) {
        if (this.text === '\\') {
            this.text += token;
            return this;
        }
        return this.case_default(token, kwargs);
    }

    case_default(token, kwargs) {
        if (this.text === '\\') {
            this.text += token;
            return this;
        }
        return this.parent.parse(this.text, this.kwargs).parse(token, kwargs);
    }

    strFormat() {
        return this.text;
    }

    toString() {
        return this.text;
    }
}

bindCases(Command, [
    [Command.ascii, Command.prototype.case_letter],
    [[' '], Command.prototype.case_space],
    [['*'], Command.prototype.case_star],
    [[':', '%', '_', '{', '}', '\\', '#', ',', ';', '!'], Command.prototype.case_symbol],
], Command.prototype.case_default);

class CommandParser extends AbstractParser {
    constructor(caret, kwargs = {}) {
        const command = new Command({ ...kwargs, text: '\\' }, caret);
        super(command);
    }
}

class NewLine extends MatchTrait(Node) {
    constructor(kwargs = {}, parent = null) {
        super({ indent: 0, ...kwargs }, parent);
        this.newline_count = 1;
        this.next = false;
    }

    parse(token, kwargs = {}) {
        const fun = lookupCase(this, token);
        if (fun)
            return fun.call(this, token, kwargs);
        return this.case_default(token, kwargs);
    }

    case_newline() {
        this.indent = 0;
        this.newline_count += 1;
        return this;
    }

    case_space() {
        this.indent += 1;
        return this;
    }

    case_tab() {
        this.indent += 4;
        return this;
    }

    case_default(token, kwargs) {
        const caret = this.parent;
        const nextKwargs = { ...this.kwargs };
        if (this.next)
            nextKwargs.next = token;
        return caret.parent.insert_newline(caret, this.newline_count, this.indent, nextKwargs).parse(token, kwargs);
    }
}

bindCases(NewLine, [
    [['\n'], NewLine.prototype.case_newline],
    [[' '], NewLine.prototype.case_space],
    [['\t'], NewLine.prototype.case_tab],
], NewLine.prototype.case_default);

class NewLineParser extends AbstractParser {
    constructor(caret, next = false, kwargs = {}) {
        const line = new NewLine(kwargs, caret);
        super(line);
        line.next = next;
    }
}

export class LatexParser extends AbstractParser {
    constructor() {
        super(null);
        this.init();
    }

    init() {
        const caret = new LatexCaret({ start_idx: 0 });
        this.caret = caret;
        this.root = new LatexDocument([caret]);
    }

    toString() {
        return String(this.root);
    }

    build(text) {
        this.init();
        const chars = [...text];
        for (let start_idx = 0; start_idx < chars.length; start_idx++)
            this.parse(chars[start_idx], { start_idx });
        this.parse('', { start_idx: chars.length });
        return this.root;
    }
}

export {
    LatexArgsNullSeparated,
    LatexArgsSpaceSeparated,
    LatexBigOperator,
    LatexBracketGroup,
    LatexCommand,
    LatexInfix,
    LatexMathOp,
    LatexParenthesisGroup,
    LatexQuantifier,
    LatexSizingGroup,
    LatexUnaryFunction,
    LatexUnaryOperator,
    input_priority,
};
