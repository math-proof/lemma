/**
 * Leaf Lean nodes: caret, token, comments, and the empty binary token classes.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { constantHeads, escapeSpecialsForLatex, isIdentContinueToken, isMathVariable } from './utility.js';
import { LeanBinary } from './abstract.js';
import { Lean } from './base.js';

const L = Lean.classes;

export class LeanCaret extends Lean {
    static { this.register(); }

    append($new) {
        if (typeof $new === 'string') {
            $new = L[$new];
            this.parent.replace(this, new $new(this, this.indent, this.level));
            return this;
        }
        this.parent.replace(this, $new);
        return $new;
    }

    is_indented() {
        return this.parent instanceof L.LeanArgsNewLineSeparated;
    }

    is_outsider() {
        return true;
    }

    toJSON() {
        return '';
    }

    latexFormat() {
        return '';
    }

    /**
     * The `\n` token is the line it ends. This caret receives the following
     * line (`k` counts extra breaks).
     * @param {number} [k]
     * @returns {this}
     */
    stampFollowingLine(k = 0) {
        if (Lean.currentLine != null) this.line = Lean.currentLine + 1 + k;
        return this;
    }

    push_accessibility($new, $accessibility) {
        const Ctor = L[$new];
        if (!Ctor) {
            throw new Error(`push_accessibility: unknown class "${$new}" (accessibility modifier "${$accessibility}")`);
        }
        this.parent.replace(this, new Ctor($accessibility, this, this.indent, this.level));
        return this;
    }

    push_block_comment(comment, docstring, commentLine = null, ateNewline = false) {
        const parent = this.parent;
        const Cls = docstring ? LeanDocString : LeanBlockComment;
        const trailing = comment.match(/\n+ *$/)?.[0] ?? '';
        const body = comment.slice(0, comment.length - trailing.length);
        const leading = body.match(/^\n*/)[0];
        const node = new Cls(body.slice(leading.length), this.indent, this.level);
        if (trailing) node.kwargs.trailing = trailing;
        // An empty prefix records an inline opener. Undefined lets a generated
        // docstring choose its own delimiter layout.
        if (docstring || leading) node.kwargs.leading = leading;
        if (commentLine != null) node.line = commentLine;
        parent.replace(this, node);
        // Let the normal newline handler establish the do body's indentation.
        if (parent.parent instanceof L.LeanDo) return node;
        parent.push(this);
        // This caret was the comment's opening line. It is now the next
        // statement, which renders after the comment's full span. A one-line
        // comment only moves when the newline after `-/` was consumed; that
        // caret is the following line (often the blank line before the lemma).
        const span = node.height;
        if (typeof this.line === 'number' && (span > 1 || (ateNewline && span >= 1)))
            this.line += span > 1 ? span : 1;
        return this;
    }

    push_left(func) {
        func = L[func];
        this.parent.replace(this, new func(this, this.indent, this.level));
        return this;
    }

    push_line_comment(comment) {
        const parent = this.parent;
        const $new = new LeanLineComment(comment, this.indent, this.level);
        parent.replace(this, $new);
        return $new;
    }

    strFormat() {
        return '';
    }
}

function bareLog(tok) {
    if (tok.parent instanceof L.LeanProperty) return false;
    let p = tok.parent;
    while (p && !(p instanceof L.LeanModule)) {
        if (p instanceof L.LeanOpen) return false;
        p = p.parent;
    }
    return true;
}

function moduleOpens(node, namespace) {
    let root = node;
    while (root?.parent) root = root.parent;
    if (!root) return false;
    if (!root._opens) root._opens = new Map();
    if (root._opens.has(namespace)) return root._opens.get(namespace);
    let yes = false;
    const see = (n) => {
        if (!n || yes) return;
        if (n instanceof L.LeanToken && n.text === namespace) {
            let p = n.parent;
            while (p && !(p instanceof L.LeanModule)) {
                if (p instanceof L.LeanOpen) {
                    yes = !p.local;
                    break;
                }
                if (p instanceof L.LeanDef || p instanceof L.LeanLemma || p instanceof L.LeanTheorem) break;
                p = p.parent;
            }
        }
        const arg = n.arg;
        if (arg && arg !== n) see(arg);
        if (Array.isArray(n.args)) for (const a of n.args) see(a);
    };
    see(root);
    root._opens.set(namespace, yes);
    return yes;
}

export class LeanToken extends Lean {
    static { this.register(); }

    static isHoleName(name) {
        return /^[\p{L}_]/u.test(name) && isIdentContinueToken(name);
    }

    get isNamedHole() {
        return this.text.startsWith('?') && this.text !== '?_' &&
            !(this.parent instanceof L.LeanDoubleAngleQuotation) &&
            LeanToken.isHoleName(this.text.slice(1));
    }

    /** @type {string} */
    text;

    /** @type {Record<string, unknown> | null} */
    cache = null;

    static subscript = {
        'ₐ': 'a',
        'ₑ': 'e',
        'ₕ': 'h',
        'ᵢ': 'i',
        'ⱼ': 'j',
        'ₖ': 'k',
        'ₗ': 'l',
        'ₘ': 'm',
        'ₙ': 'n',
        'ₒ': 'o',
        'ₚ': 'p',
        'ᵣ': 'r',
        'ₛ': 's',
        'ₜ': 't',
        'ᵤ': 'u',
        'ᵥ': 'v',
        'ₓ': 'x',
        'ₔ': 'ə',
        '₀': '0',
        '₁': '1',
        '₂': '2',
        '₃': '3',
        '₄': '4',
        '₅': '5',
        '₆': '6',
        '₇': '7',
        '₈': '8',
        '₉': '9',
        'ᵦ': '\\beta',
        'ᵧ': '\\gamma',
        'ᵨ': '\\rho',
        'ᵩ': '\\phi',
        'ᵪ': '\\chi',
    };

    /** @type {RegExp | null} */
    static subscript_keys = null;

    static supscript = {
        '⁰': '0',
        '¹': '1',
        '²': '2',
        '³': '3',
        '⁴': '4',
        '⁵': '5',
        '⁶': '6',
        '⁷': '7',
        '⁸': '8',
        '⁹': '9',
        'ᵐ': '\\mathrm{m}',
        'ᶠ': '\\mathrm{f}',
        'ᵅ': 'alpha',
        'ᵝ': 'beta',
        'ᵞ': 'gamma',
        'ᵟ': 'delta',
        'ᵋ': 'epsilon',
        'ᵑ': 'eta',
        'ᶿ': 'theta',
        'ᶥ': 'iota',
        'ᶺ': 'lambda',
        'ᵚ': 'omega',
        'ᶹ': 'upsilon',
        'ᵠ': 'phi',
        'ᵡ': 'chi',
    };

    /** @type {RegExp | null} */
    static supscript_keys = null;

    static {
        const escClass = (/** @type {Record<string, string>} */ m) =>
            Object.keys(m)
                .map((k) => {
                    const ch = [...k][0];
                    return /[\]\\^-]/.test(ch) ? `\\${ch}` : k;
                })
                .join('');
        LeanToken.subscript_keys = new RegExp(`[${escClass(LeanToken.subscript)}]+`, 'u');
        LeanToken.supscript_keys = new RegExp(`[${escClass(LeanToken.supscript)}]+`, 'u');
    }

    /**
     * @param {string} text
     * @param {number} indent
     * @param {number} level
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(text, indent, level, parent = null) {
        super(indent, level, parent);
        this.text = text;
        // Leaf tokens are created while the parser is at their token, so this is
        // the exact 1-based source line.
        if (Lean.currentLine != null) this.line = Lean.currentLine;
    }

    clone() {
        const copy = super.clone();
        copy.cache = null;
        return copy;
    }

    append($new, $func) {
        // `f fun a ↦ body` / `lintegral_congr fun a ↦ …` — expr keywords arrive via
        // append(LeanFun,'expr'), not push_token. Climbing to LeanAssign drops the
        // lambda (echo becomes `f ↦ body`). Mirror push_token: space-separate onto this.
        if (typeof $new === 'string' && ($func === 'expr' || $func === 'operator')) {
            const Ctor = L[$new];
            if (Ctor && this.parent) {
                const c = new LeanCaret(this.indent, this.level);
                const node = new Ctor(c, this.indent, this.level);
                // In `Set.range fun x => …` the lambda applies to the whole
                // dotted head, just as it does for a parenthesized argument.
                const head = $new === 'LeanFun' && this.parent instanceof L.LeanProperty &&
                    this.parent.rhs === this ? this.parent : this;
                head.parent.replace(head, new L.LeanArgsSpaceSeparated([head, node], head.indent, head.level));
                return c;
            }
        }
        if (this.parent) return this.parent.insert(this, $new, $func);
    }

    ends_with_2_letters() {
        return /[a-zA-Z]{2,}$/.test(this.text);
    }

    equals(other) {
        if (other instanceof LeanToken) return this.text === other.text;
    }

    is_parallel_operator() {
        return /_\?+$/.test(this.text);
    }

    isProp(vars) {
        return (vars[this.text] ?? null) === 'Prop';
    }

    is_TypeStar() {
        switch (this.text) {
            case 'Sort':
            case 'Type':
            case 'ℝ':
                return true;
        }
    }

    is_variable() {
        return /^[\p{L}_][\p{L}\p{N}_]*$/u.test(this.text);
    }

    /**
     * Numeric literals, double-struck digits `𝟘`, `𝟚`–`𝟡`, and anonymous
     * placeholder leaves `_` stay literal without consuming a free-leaf slot.
     * Named constants use nullary heads. Free mathematical variables
     * become `$n`, numbered by first appearance (`√a + a²` → `Add(Sqrt($1))(Square($1))`).
     * Names bound by a surrounding big operator or quantifier become De Bruijn `?0`, `?1`, …
     * when `ctx.binders` is present (`?0` is nearest). Regex generation turns `$n` back into `_`.
     * @param {{ leaves: Map<string, number>, binders?: string[] }} [ctx]
     */
    toJSON(ctx = { leaves: new Map() }) {
        if (this.text === '') return '';
        if (this.text === '_') return '_';
        // Canonical heads. A path token cannot contain `𝟙` or `∞`.
        if (this.text === '𝟙') return { One: [] };
        if (this.text === '∞') return { Infty: [] };
        // ASCII numerals and the other double-struck digits are constants, like `Complex.I`.
        if (/^\d+$/.test(this.text) || /^[\u{1D7D8}\u{1D7DA}-\u{1D7E1}]$/u.test(this.text)) return this.text;
        const binders = ctx.binders;
        if (Array.isArray(binders)) {
            for (let i = binders.length - 1; i >= 0; i--) {
                if (binders[i] === this.text) return `?${binders.length - 1 - i}`;
            }
        }
        if (this.text === 'I') return 'I';
        const constantHead = constantHeads.get(this.text);
        // A declaration-signature binder (`{π : Measure Ω}`) scopes over the
        // declaration's types and body; it is a variable leaf like other math
        // variables, not the constant head (`π` → `Pi`).
        const namedHead = constantHead
            || (this.is_variable() && !this.text.startsWith('_') && !isMathVariable(this.text)
                ? this.text.charAt(0).toUpperCase() + this.text.slice(1)
                : null);
        if (namedHead && !Lean._declarationBinders(this).includes(this.text))
            return constantHead ? { [constantHead]: [] } : { [namedHead]: [] };
        const leaves = ctx.leaves;
        if (!leaves.has(this.text)) leaves.set(this.text, leaves.size + 1);
        return `$${leaves.get(this.text)}`;
    }

    latexArgs(_syntax) {
        return [];
    }

    latexFormat() {
        if (this.text === '𝒩' || this.text === 'gaussianReal' || this.text === 'multivariateGaussian') return '\\mathcal{N}';
        if (this.text === 'chiSquare' || this.text === 'chiSquaredReal') return '\\mathcal{X}^{2}';
        if (this.text === 'fisherReal') return '\\mathrm{F}';
        if (this.text === '∇') return '\\nabla';
        if (this.text === '∞') return '\\infty';
        if (/^[ℝℚ]≥0∞?$/u.test(this.text))
            return `${this.text[0]}_{\\ge 0}${this.text.endsWith('∞') ? '^{\\infty}' : ''}`;
        let text = escapeSpecialsForLatex(this.text);
        if (text === this.text) {
            const sk = LeanToken.subscript_keys;
            const spk = LeanToken.supscript_keys;
            const sub = LeanToken.subscript;
            const sup = LeanToken.supscript;
            if (sk) {
                text = text.replace(sk, (m) => {
                    const inner = [...m].map((ch) => (sub[ch] !== undefined ? sub[ch] : ch)).join('');
                    return `_{${inner}}`;
                });
            }
            if (spk) {
                text = text.replace(spk, (m) => {
                    const inner = [...m].map((ch) => (sup[ch] !== undefined ? sup[ch] : ch)).join('');
                    return `^{${inner}}`;
                });
            }
            if (text.startsWith('_')) text = `\\${text}`;
        }
        if (this.kwargs.isRandomArgument) return `{\\color{magenta} {${text}}}`;
        if (this.kwargs.isRandomVariable && !this.kwargs.neverRed) return `{\\color{red} {${text}}}`;
        return text;
    }

    lower() {
        this.text = this.text.toLowerCase();
        return this;
    }

    operand_count() {
        const m = /\?*$/.exec(this.text);
        return m ? m[0].length : 0;
    }

    push_quote(quote) {
        this.text += quote;
        return this;
    }

    push_token(word) {
        const level = this.level;
        const $new = new LeanToken(word, this.indent, level);
        this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, $new], this.indent, level));
        return $new;
    }

    regexp() {
        return ['_'];
    }

    starts_with_2_letters() {
        return /^[a-zA-Z]{2,}/.test(this.text);
    }

    strFormat() {
        // Importing the echo tactic also imports `ENNReal.log` and `ENNReal.log_one`.
        // A file that `open`s `Real` elaborates the bare names as the real ones.
        if (
            (this.text === 'log' || this.text === 'log_one' || this.text === 'log_zero') &&
            bareLog(this) &&
            moduleOpens(this, 'Real')
        )
            return 'Real.' + this.text;
        return this.text;
    }

    tactic_block_info() {
        const map = [];
        map[0] = [this];
        this.cache ??= {};
        this.cache.size = 1;
        return map;
    }

    tokens_space_separated() {
        return [this];
    }
}

export class LeanLineComment extends Lean {
    static { this.register(); }

    /**
     * @param {string} text
     * @param {number} indent
     * @param {number} level
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(text, indent, level, parent = null) {
        super(indent, level, parent);
        this.text = text;
    }

    get operator() {
        return '--';
    }

    get command() {
        return '%';
    }

    is_comment() {
        return true;
    }

    is_indented() {
        // A trailing `-- note` shares the previous argument's last line.
        const p = this.parent;
        if (
            p instanceof L.LeanArgsNewLineSeparated ||
            p instanceof L.LeanStatements ||
            p instanceof L.LeanDeclarationEquations
        ) {
            const i = p.args?.indexOf(this) ?? -1;
            const prev = i > 0 ? p.args[i - 1] : null;
            if (prev && Lean.lastSourceLine(prev) === this.line) return false;
        }
        switch (this.text) {
            case 'given': {
                let parent = this.parent;
                if (
                    parent instanceof L.LeanArgsNewLineSeparated &&
                    (parent = parent.parent) instanceof L.LeanArgsIndented &&
                    (parent = parent.parent) instanceof L.LeanColon &&
                    (parent = parent.parent) instanceof L.LeanAssign &&
                    parent.parent instanceof L.LeanLemma
                )
                    return false;
                break;
            }
            case 'proof': {
                let parent = this.parent;
                if (parent instanceof L.LeanStatements) {
                    if (parent.parent instanceof L.LeanBy) parent = parent.parent;
                    if ((parent = parent.parent) instanceof L.LeanAssign) {
                        const gp = parent.parent;
                        // `lemma t := by\n-- proof` and `lemma t : T where\n  f := by\n-- proof`.
                        if (gp instanceof L.LeanLemma) return false;
                        if (
                            gp instanceof L.LeanStatements &&
                            gp.structInst === true &&
                            gp.parent instanceof L.LeanWhere &&
                            gp.parent.parent instanceof L.LeanDef
                        )
                            return false;
                    }
                } else if (parent instanceof L.LeanArgsNewLineSeparated) {
                    if ((parent = parent.parent) instanceof L.LeanAssign && parent.parent instanceof L.LeanLemma)
                        return false;
                }
            }
            case 'imply': {
                let parent = this.parent;
                if (
                    parent instanceof L.LeanStatements &&
                    (parent = parent.parent) instanceof L.LeanColon &&
                    (parent = parent.parent) instanceof L.LeanAssign &&
                    parent.parent instanceof L.LeanLemma
                )
                    return false;
                break;
            }
            default:
                if (this.parent instanceof L.LeanTactic) return false;
        }
        return true;
    }

    is_outsider() {
        return /^(created|updated) on (\d\d\d\d-\d\d-\d\d)$/.test(this.text);
    }

    /** Stable fingerprint for `-- proof` / `-- imply` / `-- given`: indent can differ after re-parse. */
    toJSON() {
        const t = this.text;
        if (t === 'proof' || t === 'imply' || t === 'given') {
            return `  -- ${t}`;
        }
        const body = typeof t === 'string' ? t.trim() : t;
        return `${this.operator}${this.sep()}${body}`;
    }

    /**
     * Imply/given latex is KaTeX math (`align*`). A bare `\%…` showed a literal `%` and then
     * math-mode ate spaces (`local path` → `localpath`). Emit green `\text{-- …}` instead so
     * line comments match `-- proof` / `-- given` (`.green`) and stay readable.
     */
    latexFormat() {
        if (this.text === 'imply' || this.text === 'given' || this.text === 'proof') return '';
        const body = String(this.text)
            .replace(/\\/g, '\\textbackslash{}')
            .replace(/([#$%&_{}])/g, '\\$1')
            .replace(/~/g, '\\textasciitilde{}')
            .replace(/\^/g, '\\textasciicircum{}');
        return `{\\color{green}\\text{--${this.sep()}${body}}}`;
    }
    sep() {
        return ' ';
    }

    strFormat() {
        return `${this.operator}${this.sep()}${this.text}`;
    }
}

export class LeanBlockComment extends Lean {
    static { this.register(); }

    /**
     * @param {string} text
     * @param {number} indent
     * @param {number} level
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(text, indent, level, parent = null) {
        super(indent, level, parent);
        this.text = text;
    }

    is_comment() {
        return true;
    }

    is_indented() {
        return !(this.parent instanceof L.LeanArgsSpaceSeparated);
    }

    sep() {
        return '';
    }

    strFormat() {
        // `/-!\n…\n-/` keeps the closer on its own line. Dropping that break
        // shifts every later node up by one.
        const trailing = this.kwargs.trailing ?? '';
        return `/-${this.kwargs.leading ?? ''}${this.text}${trailing}-/`;
    }

    toJSON() {
        return String(this);
    }
}

export class LeanDocString extends LeanBlockComment {
    static { this.register(); }

    /**
     * @param {string} text
     * @param {number} indent
     * @param {number} level
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(text, indent, level, parent = null) {
        super(text, indent, level, parent);
    }

    is_indented() {
        return false;
    }

    strFormat() {
        const leading = this.kwargs.leading;
        const trailing = this.kwargs.trailing ?? '';
        if (leading !== undefined) return `/--${leading}${this.text}${trailing}-/`;
        // A one-line `/-- … -/` stays one line. A break in the body keeps the
        // opening and closing delimiters on their own lines.
        if (!this.text.includes('\n')) return `/--${this.text}-/`;
        return `/--\n${this.text}\n-/`;
    }
}

export class Lean_ominus extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class Lean_oslash extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class Lean_circledcirc extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class Lean_circledast extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class Lean_circledequal extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class Lean_circleddash extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class Lean_boxplus extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class Lean_boxminus extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class Lean_boxtimes extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class Lean_boxdot extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;
}

export class LeanEDiv extends LeanBinary {
    static { this.register(); }

    static input_priority = 70;
}
