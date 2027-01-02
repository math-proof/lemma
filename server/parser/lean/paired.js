/**
 * Paired delimiters: `LeanPairedGroup` and parenthesis, bracket, brace, abs,
 * norm, inner, ceil, floor, white square bracket, and angle quotations.
 *
 * Arithmetic classes are consulted only from methods (`instanceof`).
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { Closable } from '../node.js';
import { LeanUnary } from './abstract.js';
import { Lean } from './base.js';
import { leanIsInfixContinue } from './utility.js';

const L = Lean.classes;

/**
 * `a * Matrix.hstack` → the trailing `Matrix.hstack` property; an ongoing call
 * (`Matrix.hstack (A)`) → that `ArgsSpaceSeparated`. `null` when the rightmost
 * term is not a namespace/class function.
 * @param {Lean | null} node
 * @returns {Lean | null}
 */
function trailing_namespace_call(node) {
    const isCall = (n) => n instanceof L.LeanArgsSpaceSeparated && n.args[0] instanceof L.LeanProperty
        && L.LeanProperty.isNamespace(n.args[0].lhs);
    while (node && !(node instanceof L.LeanProperty) && !isCall(node) && node.rhs) node = node.rhs;
    if (node instanceof L.LeanProperty) return L.LeanProperty.isNamespace(node.lhs) ? node : null;
    return isCall(node) ? node : null;
}

/**
 * Abstract paired delimiters. Uses `Closable(LeanUnary)` like `MarkdownLink extends Closable(MarkdownArgs)` in `markdown.js`.
 */
export class LeanPairedGroup extends Closable(LeanUnary) {
    static { this.register(); }

    static input_priority = 60;

    argFormat() {
        return '%s';
    }

    /**
     * @param {Lean} caret
     * @param {string | typeof Lean} func
     * @param {string} type
     */
    insert(caret, func, type) {
        if (this.arg === caret) {
            if (caret instanceof L.LeanCaret) {
                const Ctor = typeof func === 'string' ? L[func] : func;
                this.arg = new Ctor(caret, this.indent, caret.level);
                return caret;
            }
            if (caret instanceof L.LeanToken) {
                const $new = new L.LeanCaret(this.indent, caret.level);
                const Ctor = typeof func === 'string' ? L[func] : func;
                this.arg = new L.LeanArgsSpaceSeparated([this.arg, new Ctor($new, this.indent, caret.level)], this.indent, caret.level);
                return $new;
            }
        }
        if (this.parent) return this.parent.insert(this, func, type);
    }

    insert_comma(caret) {
        caret = new L.LeanCaret(this.indent, caret.level);
        const a = this.arg;
        if (a instanceof L.LeanArgsCommaSeparated) {
            a.push(caret);
        } else {
            this.arg = new L.LeanArgsCommaSeparated([a, caret], this.indent, caret.level);
        }
        return caret;
    }

    insert_semicolon(caret) {
        caret = new L.LeanCaret(this.indent, caret.level);
        const a = this.arg;
        if (a instanceof L.LeanSemicolon) {
            a.push(caret);
        } else {
            this.arg = new L.LeanSemicolon([a, caret], this.indent, caret.level);
        }
        return caret;
    }

    insert_if(caret) {
        if (this.arg === caret && caret instanceof L.LeanCaret) {
            this.arg = new L.LeanIte([caret], caret.indent, caret.level);
            return caret;
        }
        if (this.parent && typeof this.parent.insert_if === 'function') return this.parent.insert_if(caret);
        throw new Error(`insert_if is unexpected for ${this.constructor.name}`);
    }

    insert_newline(caret, newline_count, indent, next) {
        if (this.indent > indent) {
            return super.insert_newline(caret, newline_count, indent, next);
        }
        if (this.indent <= indent) {
            if (caret instanceof L.LeanCaret) {
                if (indent === this.indent) indent = this.indent + 2;
                caret.indent = indent;
                if (this instanceof LeanBrace) {
                    this.arg = new L.LeanStatements([caret], indent, caret.level);
                    return caret;
                }
                this.arg = new L.LeanArgsCommaSeparated([caret], indent, caret.level);
                return caret;
            }
            if (indent === this.indent) return caret;
            if (indent > this.indent) {
                if (caret instanceof L.LeanArgsSpaceSeparated) {
                    return this.push_args_indented(indent, newline_count, false);
                }
            }
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    insert_tactic(caret, token) {
        if (caret instanceof L.LeanCaret) return this.insert_word(caret, token);
        if (this.parent) return this.parent.insert_tactic(caret, token);
        throw new Error(`LeanPairedGroup.insert_tactic: unexpected for ${this.constructor.name}`);
    }

    is_Expr() {
        return true;
    }

    /**
     * After the closing delimiter, a new token/space-separated arg arrives.
     * Push it into the parent's arg list (or wrap self+new in LeanArgsSpaceSeparated),
     * so tokens like `hsec_y` after `«\sf{y}»` are not swallowed.
     */
    append($new, _func) {
        // A declaration keyword right after `@[…]` completes the attribute
        // (`LeanDecorator.push_accessibility`); it is not another juxtaposed argument.
        if (_func === 'delspec') return this.parent.append($new, _func);
        const {indent, level} = this;
        const caret = new L.LeanCaret(indent, level);
        if (typeof $new === 'string') {
            const Ctor = L[$new];
            const node = new Ctor(caret, indent, level);
            if (this.parent instanceof L.LeanArgsSpaceSeparated) {
                this.parent.push(node);
            } else {
                // Wrap the closed group itself (not its contents): `(a _) fun t => ?_` must not become `(a _ fun t => ?_)`.
                this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, node], indent, level));
            }
            return caret;
        }
        this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, $new], indent, level));
        return $new;
    }

    is_indented() {
        const parent = this.parent;
        return !(
            parent instanceof L.LeanTactic ||
            parent instanceof L.LeanArgsCommaSeparated ||
            parent instanceof L.LeanAssign ||
            parent instanceof L.LeanArgsSpaceSeparated ||
            parent instanceof L.LeanBinaryBoolean ||
            parent instanceof L.LeanRightarrow ||
            parent instanceof L.LeanUnaryArithmeticPre ||
            parent instanceof L.LeanNot ||
            parent instanceof L.LeanArithmetic ||
            parent instanceof L.LeanProperty ||
            parent instanceof L.LeanColon ||
            parent instanceof L.LeanUnaryArithmeticPost ||
            parent instanceof LeanPairedGroup ||
            parent instanceof L.LeanBigOperator ||
            parent instanceof L.LeanGet ||
            parent instanceof L.LeanGetElemQue ||
            parent instanceof L.LeanGetElemQuote
        );
    }

    /** @param {string} funcName e.g. 'LeanParenthesis' */
    push_right(funcName) {
        if (this.constructor.name === funcName) {
            this.is_closed = true;
            if (this.arg instanceof L.LeanCaret && Lean.currentLine === this.line)
                this.arg.line = this.line;
            // `a[i]'(proof)` is a complete term; stay on the get-elem so `*`, `.`, `[` bind outside the proof.
            if (this.parent instanceof L.LeanGetElemQuote && this.parent.args[2] === this)
                return this.parent;
            // `𝔼[…](…)`, `ℙ[…](…)` / `ℙ[…]{…}`, `𝕍𝕒𝕣[…](…)` → LeanBigOperator bound+scope
            // `max[…](…)`, `max⁻¹[…](…)`, … → LeanLimitsBigOp
            if (
                (this instanceof LeanParenthesis || this instanceof LeanBrace) &&
                (L.LeanRandomBigOp || L.LeanLimitsBigOp)
            ) {
                const promoted =
                    (L.LeanRandomBigOp && L.LeanRandomBigOp.tryPromote(this)) ||
                    (L.LeanLimitsBigOp && L.LeanLimitsBigOp.tryPromote(this));
                if (promoted) return promoted;
            }
            return this;
        }
        if (this.parent) return this.parent.push_right(funcName);
    }

    strFormat(format) {
        format = format || this.argFormat();
        const {operator} = this;
        const open = typeof operator === 'string' ? operator[0] : operator[0];
        const close = typeof operator === 'string' ? operator[1] : operator[1];
        const c = this.is_closed;
        if (c) {
            format = open + format + close;
        } else if (c == null) {
            format = open + format;
        } else {
            format += close;
        }
        return format;
    }
}

export class LeanDoubleQuotes extends LeanPairedGroup {
    static { this.register(); }

    get operator() {
        return [this.prefix + '"', '"'];
    }

    prefix = '';

    toJSON(ctx = { leaves: new Map() }) {
        const literal = String(this);
        if (!ctx.leaves.has(literal)) ctx.leaves.set(literal, ctx.leaves.size + 1);
        return '$' + ctx.leaves.get(literal);
    }
}

/**
 * Multiline module-level `(...) := by` parenthesis closing (JS serializer parity); kept outside the class so
 * Kept outside the class so the member list stays stable.
 * @param {LeanParenthesis} paren
 */
function leanParenthesisLemmaAssignByMultilineClose(paren) {
    const asn = paren.parent;
    return (
        asn instanceof L.LeanAssign &&
        asn.parent instanceof L.LeanModule &&
        asn.rhs instanceof L.LeanBy &&
        (asn.indent ?? 0) > 0 &&
        String(paren.arg).includes('\n')
    );
}

/** Parentheses: inner `level` for rainbow LaTeX. Method order follows the reference `LeanParenthesis` class. */
export class LeanParenthesis extends LeanPairedGroup {
    static { this.register(); }

    /**
     * @param {Lean} arg
     * @param {number} indent
     * @param {number} level
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(arg, indent, level, parent = null) {
        super(arg, indent, level, parent);
        this.arg.level++;
    }

    get stack_priority() {
        return 10;
    }

    get operator() {
        return '()';
    }

    /**
     * A parenthesized operand of `⟂ᵢ` is a *joint* random variable: give it the
     * head `Joint` in the fingerprint instead of being transparent.
     * `(x, y) ⟂ᵢ[π] z` → `{"Indep":[{"Joint":["$1","$2"]},"$3"]}`.
     * @param {{leaves: Map<string, number>, binders: string[]}} [ctx]
     */
    toJSON(ctx = { leaves: new Map() }) {
        const inner = this.arg.toJSON(ctx);
        if (!(this.parent instanceof L.Lean_perp)) return inner;
        // `(x, y)` → `{"Joint":["$1","$2"]}`: one child per tuple component.
        return { Joint: Array.isArray(inner) ? inner : [inner] };
    }

    argFormat() {
        const arg = this.arg;
        if (this.closingBreak) return '%s' + this.closingBreak;
        if (arg instanceof L.LeanBy) {
            const stmt = arg.arg;
            if (stmt instanceof L.LeanStatements) {
                const last = stmt.args[stmt.args.length - 1];
                if (last instanceof L.LeanCaret) {
                    return `%s${' '.repeat(this.indent)}`;
                }
            }
        }
        // `𝔼[…](` ⏎ `body)` / `(` ⏎ `…`: the content starts on a later source line, so
        // the reprint keeps that break instead of pulling it onto the opening line.
        if (typeof arg?.line === 'number' && typeof this.line === 'number' && arg.line > this.line) {
            return `\n${' '.repeat(this.indent + 2)}%s`;
        }
        return '%s';
    }

    insert_newline(caret, newline_count, indent, next) {
        if (this.indent <= indent && caret === this.arg) {
            if (this.indent === indent) {
                if (caret instanceof L.LeanBy) {
                    const c2 = new L.LeanCaret(indent, caret.level);
                    const newNL = new L.LeanArgsNewLineSeparated([this.arg, c2], indent, c2.level);
                    const c = newNL.push_newlines(newline_count - 1);
                    this.arg = newNL;
                    return c;
                }
                if (next != ')')
                    // excluding next = ')' so that the parentheses can balance vertically
                    indent = this.indent + 2;
            }
            // `𝔼[…](
            //   body)`: the group just opened, so the next line is its content,
            // not an indented argument list of an empty slot.
            if (caret instanceof L.LeanCaret) return caret;
            // `(a * Matrix.hstack
            //    (A)
            //    (B))`: the indented `(` continues the trailing namespace
            // function, not the whole parenthesised expression (which would
            // become `ArgsIndented(Mul …)` and swallow the type ascriptions).
            const host = next === '(' && newline_count === 1 ? trailing_namespace_call(caret) : null;
            if (host instanceof L.LeanArgsSpaceSeparated) {
                const c = new L.LeanCaret(indent, caret.level);
                host.push(c);
                return c;
            }
            if (host && host.parent) {
                const c = new L.LeanCaret(indent, caret.level);
                host.parent.replace(host, new L.LeanArgsSpaceSeparated([host, c], host.indent, caret.level));
                return c;
            }
            // `(lhs\n    + rhs)` — an infix operator that opens the continuation
            // line continues the completed term, it is not another argument of
            // the open group. Give the operator's column to the completed term so
            // `push_arithmetic` builds a binary with `opLeadIndent`; opening an
            // indented argument list here would leave a fresh caret and make
            // `+` a unary `LeanPlus` (see `leanInfixContinue`). `|` is excluded:
            // it opens a `LeanCond` through `insert_bar`, which needs a caret.
            if (indent > this.indent && next !== '|' && leanIsInfixContinue(next)) {
                caret.pendingOpLead = indent;
                return caret;
            }
            return this.push_args_indented(indent, newline_count, false);
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    insert_unary(caret, funcName) {
        if (caret !== this.arg) {
            throw new Error(`insert_unary is unexpected for ${this.constructor.name}`);
        }
        const {indent} = this;
        const Ctor = L[funcName];
        let caretOut;
        let newNode;
        if (caret instanceof L.LeanCaret) {
            if (Lean.currentLine != null && typeof caret.line === 'number' && caret.line < Lean.currentLine)
                caret.line = Lean.currentLine;
            newNode = new Ctor(caret, indent, caret.level);
            caretOut = caret;
        } else {
            const level = caret.level;
            caretOut = new L.LeanCaret(indent, level);
            newNode = new L.LeanArgsSpaceSeparated(
                [this.arg, new Ctor(caretOut, indent, level)],
                indent,
                level,
            );
        }
        this.arg = newNode;
        return caretOut;
    }

    is_indented() {
        const parent = this.parent;
        if (parent instanceof L.LeanColon && parent.parent instanceof L.LeanModule) {
            const rhs = parent.rhs;
            if (
                rhs instanceof L.LeanStatements &&
                rhs.args.length === 1 &&
                rhs.args[0] instanceof L.LeanLineComment &&
                rhs.args[0].text === 'imply'
            ) {
                const mod = parent.parent;
                const index = mod.args.indexOf(parent);
                const next = index >= 0 && index + 1 < mod.args.length ? mod.args[index + 1] : null;
                if (next instanceof L.LeanLet || next instanceof L.LeanQuantifier) {
                    return true;
                }
            }
        }
        if (parent instanceof L.LeanProperty) {
            const stmts = parent.parent;
            if (stmts instanceof L.LeanStatements) {
                const index = stmts.args.indexOf(parent);
                if (index > 0) {
                    const prev = stmts.args[index - 1];
                    if (prev instanceof L.LeanLineComment && prev.text === 'imply') {
                        return true;
                    }
                }
            }
        }
        if (parent instanceof L.LeanStatements && this.indent > 0) return true;
        // When LeanArgsIndented itself is indented, it prefixes the block — avoid double indent.
        if (parent instanceof L.LeanArgsIndented && this.indent > 0 && !parent.is_indented()) return true;
        if (leanParenthesisLemmaAssignByMultilineClose(this)) return true;
        if (parent instanceof L.LeanRelational && this.indent > parent.indent && parent.parent instanceof L.LeanArgsNewLineSeparated)
            return true;
        return parent instanceof L.LeanArgsNewLineSeparated || L.LeanArgsCommaSeparated.startsNewLine(this) || L.LeanIte.branchIndented(this);
    }

    isMatMulContext() {
        return this.parent != null && this.parent.isMatMulContext();
    }

    isProp(vars) {
        return this.arg.isProp(vars);
    }

    /**
     * Whether this paren is the event/body of a `ℙ[…]` / `𝔼[…]` application: `ℙ[π](this)`,
     * `ℙ[π](this).toReal`, or mid-juxtaposition `∇[θ] ℙ[π](this).toReal`.
     * @param {'prob'|'expect'|null} kind  restrict to ℙ / 𝔼, or either when null
     */
    isProbExpectEventParen(kind = null) {
        const {LeanProperty, LeanArgsSpaceSeparated} = L;
        let self = this;
        let p = this.parent;
        if (p instanceof LeanProperty && p.args[0] === this) {
            self = p; // `….toReal`
            p = p.parent;
        }
        // After promote: scope of LeanExpect / LeanProb
        if (p instanceof L.LeanExpect && p.scope === self)
            return kind !== 'prob';
        if (p instanceof L.LeanProb && p.scope === self)
            return kind !== 'expect';
        if (!(p instanceof LeanArgsSpaceSeparated)) return false;
        const i = p.args.indexOf(self);
        if (i <= 0) return false;
        const head = p.args[i - 1];
        if (kind !== 'expect' && LeanArgsSpaceSeparated.isProbBinderHead(head)) return true;
        if (kind !== 'prob' && LeanArgsSpaceSeparated.isExpectBinderHead(head)) return true;
        return false;
    }

    isProbEventParen() {
        return this.isProbExpectEventParen('prob');
    }

    isExpectBodyParen() {
        return this.isProbExpectEventParen('expect');
    }

    /** `ℙ[…](…)` / `𝔼[…](…)`, also under a trailing projection: `ℙ[π](…).toReal`. */
    isProbExpectParen() {
        return this.isProbExpectEventParen();
    }

    /** Rendered as `\left(…\right)` (not elided / not a multi-row block), so a `\middle` may sit inside. */
    isLatexStretchy() {
        return this.latexFormat() === this.toColor();
    }

    /**
     * The conditioning `|` directly inside these parentheses: `𝔼[…](body | cond)`, `𝔼[…](body | y, z)`,
     * `ℙ[…](x = a | y = b)` or `(X ⟂ᵢ Y | Z)`. Returns the `LeanCond`, or null when the parentheses do not
     * stretch (then the bar stays a plain `|`). Set-builder / match / abs bars never reach here.
     */
    conditioningBar() {
        const {LeanCond, LeanArgsCommaSeparated, Lean_perp} = L;
        const arg = this.latexContentArg();
        const probExpect = this.isProbExpectParen();
        const bar =
            arg instanceof LeanCond ? arg
            : probExpect && arg instanceof LeanArgsCommaSeparated && arg.args[0] instanceof LeanCond ? arg.args[0]
            : null;
        if (!bar || !(probExpect || Lean_perp.independenceOf(bar.lhs))) return null;
        return this.isLatexStretchy() ? bar : null;
    }

    /**
     * `\middle|` must be at the same group level as its `\left(` / `\right)` (KaTeX: "\middle without
     * preceding \left" otherwise), so the bar is emitted directly in the paren body, not inside the
     * `{…}` group of `LeanCond` / `LeanArgsCommaSeparated`: `\left({body} \,\middle|\, {cond}, {…}\right)`.
     */
    conditioningLatex(syntax) {
        const bar = this.conditioningBar();
        if (!bar) return null;
        const content = this.latexContentArg();
        const [lhs, rhs] = bar.latexArgs(syntax);
        const rest = bar === content ? [] : content.args.slice(1).map((a) => `{${a.toLatex(syntax)}}`);
        return [[`{${lhs}} ${LeanParenthesis.middleBar} {${rhs}}`, ...rest].join(', ')];
    }

    static middleBar = '\\,\\middle|\\,';

    /**
     * Nested grouping `((e))` / `(((e)))`: peel until the content is not itself a
     * parenthesis. This node still supplies one `\left(\right)` wrap. A tuple or
     * `·` section keeps its needed pair because the peel stops at the comma/`·`
     * content and the remaining outer wrap is that pair.
     */
    latexContentArg() {
        let arg = this.arg;
        while (arg instanceof LeanParenthesis) arg = arg.arg;
        return arg;
    }

    latexArgs(syntax) {
        const arg = this.latexContentArg();
        // the RV-only `ℙ`/`𝔼` forms below put `\mid` straight into the paren body: stretch it there too
        const mid = () => (this.isLatexStretchy() ? LeanParenthesis.middleBar : '\\mid');
        if (this.isProbEventParen()) {
            const rvs = L.LeanArgsSpaceSeparated.collectProbEventRVs(arg);
            if (rvs) return [rvs.map((t) => t.toLatex(syntax)).join(', ')];
            const peel = (n) => (n instanceof LeanParenthesis ? n.arg : n);
            const body = peel(arg);
            if (body instanceof L.LeanCond) {
                // `s = «\sf{s}»` (bound letter matching the RV) elides to `s`, including
                // the RA event `ℙ[π](x | s = «\sf{s}»)` → `ℙ[π](x | s)`. An observation
                // event on the left (`x = «\sf{x}»`) still elides to the RV name.
                const left = L.LeanArgsSpaceSeparated.collectProbEventRVs(body.lhs);
                const right = L.LeanArgsSpaceSeparated.collectProbEventRVs(body.rhs);
                if (right) {
                    const lhsLatex = left
                        ? left.map((t) => t.toLatex(syntax)).join(', ')
                        : body.lhs.toLatex(syntax);
                    const R = right.map((t) => t.toLatex(syntax)).join(', ');
                    return [`${lhsLatex} ${mid()} ${R}`];
                }
            }
        }
        if (this.isExpectBodyParen()) {
            const peel = (n) => (n instanceof LeanParenthesis ? n.arg : n);
            const body = peel(arg);
            if (body instanceof L.LeanCond) {
                const right = L.LeanArgsSpaceSeparated.collectProbEventRVs(body.rhs);
                if (right) {
                    const R = right.map((t) => t.toLatex(syntax)).join(', ');
                    return [`${body.lhs.toLatex(syntax)} ${mid()} ${R}`];
                }
            }
        }
        const conditioning = this.conditioningLatex(syntax);
        if (conditioning) return conditioning;
        if (arg.matrixLatexSpec())
            return [arg.toLatex(syntax)];
        if (arg instanceof L.LeanColon) {
            if (this.isLocalLetBinder())
                return [(arg.rhs.isProp({}) ? arg : arg.lhs).toLatex(syntax)];
            if (arg.lhs instanceof LeanBrace) return arg.lhs.latexArgs(syntax) ?? [arg.lhs.toLatex(syntax)];
            if (arg.rhs instanceof L.LeanToken && arg.rhs.text === 'Bool' && !this.feedsToNat()) return [arg.lhs.toLatex(syntax)];
            if (arg.isZeroOneTensor()) return [arg.toLatex(syntax)];
            if (this.isLatexArgAscription())
                return [LeanParenthesis.peelNestedTermAscription(arg.lhs).toLatex(syntax)];
        }
        if (this.isLatexGetElemOperand())
            return [arg.toLatex(syntax)];
        if (this.isLatexRedundantPrecedence() || this.isLatexJointTuple() || this.isLatexBareDiv())
            return [arg.toLatex(syntax)];
        // use peeled content (not this.args / super) so ((e)) does not nest another wrap
        return [arg.toLatex(syntax)];
    }

    isLocalLetBinder() {
        const args = this.parent;
        if (!(args instanceof L.LeanArgsSpaceSeparated) || args.args[0] === this) return false;
        const signature = args.parent instanceof L.LeanColon && args.parent.lhs === args ? args.parent : args;
        const assign = signature.parent;
        return assign instanceof L.LeanAssign && assign.isLocalLet && assign.lhs === signature;
    }

    latexFormat() {
        const arg = this.latexContentArg();
        if (arg.matrixLatexSpec())
            return '%s';
        if (arg instanceof L.LeanColon) {
            if (this.isLocalLetBinder()) return arg.rhs.isProp({}) ? this.toColor() : '%s';
            if (arg.lhs instanceof LeanBrace) return arg.lhs.latexFormat() ?? '%s';
            if (arg.rhs instanceof L.LeanToken && arg.rhs.text === 'Bool' && !this.feedsToNat()) return '\\left|{%s}\\right|';
            if (arg.isZeroOneTensor()) return '%s';
            if (this.isLatexArgAscription())
                return this.keepParenForElidedAscription() || this.elidedAscriptionNeedsParens()
                    ? this.toColor()
                    : '%s';
        }
        if (this.isLatexGetElemOperand())
            return '%s';
        if (this.isLatexRedundantPrecedence() || this.isLatexJointTuple() || this.isLatexBareDiv() ||
            this.isLatexInterval())
            return '%s';
        if (
            String(arg).includes('\n') &&
            !(arg instanceof L.LeanArgsIndented && arg.isMultilineApplication()) &&
            // A line-broken `(e : T)` is still one ascription. Dropping the
            // parentheses leaves `V : Matrix … ℝ : Matrix … ℝ*` with the second
            // colon looking like it belongs to `ℝ`.
            !(arg instanceof L.LeanColon) &&
            !this.latexParenRequired() &&
            !this.latexParenLoadBearing()
        )
            // Multi-row content (e.g. `(by …)` tactic block rendering as `align*`):
            // `\mathord{\left(...\right)}` would stretch to the full block height.
            return '%s';
        return this.toColor();
    }

    /**
     * Parentheses LaTeX must never drop, whatever the context (`=` operands, `|…|`, subscripts, own-line
     * conjuncts, …):
     * - a tuple `(a, b, c)` (anonymous constructor / `Prod.mk`, incl. the right-nested triple
     *   `(r t, s t, a t)` coerced via `Function.coeProdPi3R` / `JointRandomSymbol`): a bare `a, b, c` is not a term;
     * - a `·` section `(· t)` / `(· + 1)`: the parentheses delimit the scope of the anonymous function.
     */
    latexParenRequired() {
        // `𝔼[…](body)` / `ℙ[…](event)`: keep source parentheses for binder grouping
        // (nested `𝔼`, compound `•` / `∇` bodies, multiline bodies, peelLatex, …).
        if (this.isExpectBodyParen() || this.isProbEventParen()) return true;
        const arg = this.arg;
        // Inline `(a, b)` and multiline `(a,\n  b)` tuples both need the outer pair —
        // a bare comma list is not a term (incl. joint RV LHS of `∼[π]`).
        if (arg instanceof L.LeanArgsCommaSeparated) return true;
        return LeanParenthesis.hasOwnCdot(arg);
    }

    /**
     * Whether the multiline-content parentheses carry a grouping the surrounding infix operator
     * would otherwise lose. The parent is usually an argument block created for the line break,
     * so walk through those to the first real operator. Keep the pair when the content binds
     * looser than the operator, or when it sits on the left of a right-associative operator at
     * the same precedence (`(A ∧ B) ∧ C` must not become `A ∧ B ∧ C`).
     */
    latexParenLoadBearing() {
        const child = this.arg;
        // A following projection or infix operator would otherwise become
        // part of the multiline lambda body or its type annotation.
        if (child instanceof L.LeanFun && this.parent instanceof L.LeanBinary && this.parent.lhs === this)
            return true;
        // Infix grouping depends on precedence and on whether the term is applied.
        if (!(child instanceof L.LeanBinary) || typeof child.operator !== 'string') return false;
        // Use the parser's scripted precedence: (A * B) *ᵥ x needs the pair.
        const priority = n => n.constructor.input_priorities?.[n.subscript] ?? n.constructor.input_priority;
        const childPriority = priority(child);
        if (childPriority == null) return false;
        let below = this;
        let p = this.parent;
        while (p && !(p instanceof L.LeanBinary && typeof p.operator === 'string')) {
            if (!(p instanceof L.LeanArgs)) return false;
            if (p instanceof L.LeanArgsSpaceSeparated && p.args.length > 1 && p.args[0] === below)
                return true;
            below = p;
            p = p.parent;
        }
        if (!p) return false;
        const parentPriority = priority(p);
        if (parentPriority == null) return false;
        if (childPriority !== parentPriority) return childPriority < parentPriority;
        return p.lhs === below && p.constructor.isRightAssociative === true;
    }

    /** A `·` placeholder bound by the enclosing `( … )`: not inside a nested `( … )` (which binds its own). */
    static hasOwnCdot(node) {
        if (node instanceof L.LeanToken) return node.text === '·';
        if (!node || node instanceof LeanParenthesis || !Array.isArray(node.args)) return false;
        return node.args.some((a) => LeanParenthesis.hasOwnCdot(a));
    }

    /** `(JointRandomSymbol x y)`: the application already renders as the tuple `(x, y)` (no doubled parentheses). */
    isLatexJointTuple() {
        const arg = this.arg;
        return arg instanceof L.LeanArgsSpaceSeparated && arg.jointRandomSymbolOperands() != null;
    }

    /** `(e)` → `e` for LaTeX, unless the parentheses are required (`latexParenRequired`).
     * Also collapses nested grouping `((e))` → `(e)` before that decision.
     */
    static peelLatex(node) {
        while (node instanceof LeanParenthesis && node.arg instanceof LeanParenthesis)
            node = node.arg;
        return node instanceof LeanParenthesis && !node.latexParenRequired() ? node.arg : node;
    }

    /**
     * `(Icc a b)` renders as `\left[a, b\right]`, which is already one atom, so
     * the grouping parentheses (needed in Lean to pass an application as one
     * argument) are omitted: `ContinuousOn f (Icc a b)` → `ContinuousOn f [a, b]`.
     */
    isLatexInterval() {
        const arg = this.latexContentArg();
        return arg instanceof L.LeanArgsSpaceSeparated && arg.intervalLatexFormat() != null;
    }

    /**
     * `(a / b)` renders as `\frac{a}{b}`, which is already one atom, so the grouping
     * parentheses (needed in Lean before `•` or `: ℝ`) are omitted.
     * Expect/Prob binder parentheses stay (`latexParenRequired`).
     */
    isLatexBareDiv() {
        return this.latexContentArg() instanceof L.LeanDiv && !this.latexParenRequired();
    }

    /**
     * This parenthesis is a factor of infix `@` (matmul, priority `LeanMatMul`).
     * `@` is tokenized as its own word inside juxtaposition — `(γ ^ id) @ r`,
     * `(γ ^ id) @ fun t ↦ …` — rather than as a `LeanMatMul` node.
     * Not a factor: `f (a ^ b) @ c` (argument of `f`) and `x @ (a ^ b) y`
     * (the following term would become part of the exponent).
     */
    isMatmulTokenOperand() {
        const p = this.parent;
        if (!(p instanceof L.LeanArgsSpaceSeparated)) return false;
        const args = p.args;
        const i = args.indexOf(this);
        if (i < 0) return false;
        const isAt = (n) => n instanceof L.LeanToken && n.text === '@';
        // `… @ fun t ↦ …` groups the operator with the lambda.
        const headAt = (n) => n instanceof L.LeanArgsSpaceSeparated && isAt(n.args?.[0]);
        const prev = i > 0 ? args[i - 1] : null;
        const next = i + 1 < args.length ? args[i + 1] : null;
        const leftOf = next != null && (isAt(next) || headAt(next));
        const rightOf = prev != null && isAt(prev);
        if (!leftOf && !rightOf) return false;
        if (prev != null && !isAt(prev) && !headAt(prev)) return false;
        if (next != null && !isAt(next) && !headAt(next)) return false;
        return true;
    }

    /**
     * Parentheses only needed for Lean parsing. The inner operator binds tighter
     * than the surrounding one, so LaTeX drops them.
     * `(a ^ b) * c` is a `LeanPow` under `LeanMul`.
     * `(γ ^ id) @ r` is the same comparison against matmul priority (70):
     * `^` is 80, so the parens go; `(a + b) @ c` stays, because `+` is looser than `@`.
     */
    isLatexRedundantPrecedence() {
        const arg = this.arg;
        if (!(arg instanceof L.LeanArithmetic)) return false;
        if (this.latexParenRequired()) return false; // `(· + 1) * 2`
        // Prefer instance priority (`*ᵥ` 73, `⬝ᵥ` 72) so given latex matches Def Expr.toLatex.
        const childPri = arg.input_priority ?? arg.constructor.input_priority ?? 0;
        const p = this.parent;
        if (p instanceof L.LeanArithmetic) {
            const parentPri = p.input_priority ?? p.constructor.input_priority ?? 0;
            return childPri > parentPri;
        }
        if (this.isMatmulTokenOperand()) {
            const matmulPri = L.LeanMatMul?.input_priority ?? 70;
            return childPri > matmulPri;
        }
        return false;
    }

    /** Parenthesized GetElem base/index: `(e)[i]` → `e_i`, not `(e)_i`. */
    isLatexGetElemOperand() {
        const p = this.parent;
        if (!(
            p instanceof L.LeanGet ||
            p instanceof L.LeanGetElemQue ||
            p instanceof L.LeanGetElemQuote
        )) return false;
        // Base of `(f x)[i]` / `(a + b)[i]`: dropping the parens would read as `f x_i`.
        if (p.args[0] === this) {
            const arg = this.arg;
            return (
                arg instanceof L.LeanToken ||
                arg instanceof L.LeanProperty ||
                arg instanceof LeanPairedGroup ||
                arg instanceof L.LeanGet ||
                arg instanceof L.LeanGetElemQue ||
                arg instanceof L.LeanGetElemQuote
            );
        }
        // `e[i]'(p)` renders only the base and the index: `LeanGetElemQuote` omits
        // the range proof, so its parentheses never reach LaTeX.
        return true;
    }

    /**
     * `ℙ[…](…)` / `𝔼[…](…)` (optionally under `.toReal`), used to drop a redundant `: ℝ` cast.
     * @param {Lean} node  ascription LHS
     */
    static isProbExpectAscriptionSubject(node) {
        const {LeanProperty, LeanArgsSpaceSeparated: Args} = L;
        let n = node;
        while (n instanceof LeanProperty) n = n.args[0];
        if (n instanceof LeanParenthesis && !(n.arg instanceof L.LeanColon)) n = n.arg;
        // Promoted binder sugars: `ℙ[…](…)`, `𝔼[…](…)`, `𝕍𝕒𝕣[…](…)`.
        if (n instanceof L.LeanProb || n instanceof L.LeanExpect || n instanceof L.LeanVar)
            return true;
        if (!(n instanceof Args)) return false;
        const args = n.args;
        for (let i = 0; i < args.length - 1; i++) {
            if (Args.isProbBinderHead(args[i]) || Args.isExpectBinderHead(args[i])) return true;
        }
        return false;
    }

    /**
     * Subject of nested term casts `((e : T₁) : T₂)` after the outer cast is elided.
     * One layer leaves `(Q[:n] : Matrix … ℝ)` when the parent of that paren is the outer colon.
     * Stops at `(e : Bool)`, `{…}` lhs, `(0 : Tensor …)` / `(1 : Tensor …)`, and `(_ : P)`.
     * Does not drop `↑`.
     */
    static peelNestedTermAscription(node) {
        let cur = node;
        while (cur instanceof LeanParenthesis && cur.arg instanceof L.LeanColon) {
            const colon = cur.arg;
            if (colon.isZeroOneTensor()) break;
            if (colon.lhs instanceof LeanBrace) break;
            if (colon.rhs instanceof L.LeanToken && colon.rhs.text === 'Bool') break;
            if (
                colon.lhs instanceof L.LeanToken &&
                colon.lhs.text === '_' &&
                typeof colon.rhs.isProp === 'function' &&
                colon.rhs.isProp({})
            ) break;
            cur = colon.lhs;
        }
        return cur;
    }

    /**
     * `(f (α := T) x y : ℝ)` drops both the cast and the named argument in
     * LaTeX. Removing the pair along with the ascription would make a following
     * factor look like another argument (`a * f x y`), so this parenthesis stays
     * even though the cast type itself is omitted. Block matrices already
     * render as a single atom, so their pair is redundant.
     */
    keepParenForElidedAscription() {
        const arg = this.latexContentArg();
        if (!(arg instanceof L.LeanColon)) return false;
        const lhs = arg.lhs;
        return lhs instanceof L.LeanArgsSpaceSeparated && lhs.hasNamedImplicitArgs() && !lhs.matrixLatexSpec();
    }

    /**
     * `(a + b : T) * c`: the cast type is elided, but the inner operator still
     * binds looser than the surrounding one, so the pair must stay — bare, the
     * product would read as `a + (b * c)`. Same precedence comparison as
     * `isLatexRedundantPrecedence` for an un-ascribed `(a + b)`.
     */
    elidedAscriptionNeedsParens() {
        const arg = this.latexContentArg();
        if (!(arg instanceof L.LeanColon)) return false;
        // Compare precedence against the same expression latexArgs displays.
        const lhs = LeanParenthesis.peelNestedTermAscription(arg.lhs);
        if (!(lhs instanceof L.LeanArithmetic)) return false;
        // `[i < n] ((A ++ B) : Fin n → ℝ)`: keep the grouping pair around the
        // `++` body after hiding the cast, so the stack row stays one body.
        if (lhs instanceof L.LeanAppend && this.isBigOperatorScopeBody()) return true;
        const childPri = lhs.input_priority ?? lhs.constructor.input_priority ?? 0;
        const p = this.parent;
        if (p instanceof L.LeanArithmetic) {
            const parentPri = p.input_priority ?? p.constructor.input_priority ?? 0;
            return childPri <= parentPri;
        }
        if (this.isMatmulTokenOperand()) {
            const matmulPri = L.LeanMatMul?.input_priority ?? 70;
            return childPri <= matmulPri;
        }
        // `(a + b : T) i` / `f (a + b : T) i`: application juxtaposition binds
        // tighter than arithmetic, so without the pair the arguments would
        // spread into the sum (`a + b i`).
        if (p instanceof L.LeanArgsSpaceSeparated) return true;
        // `(a + b : T)[i]`: the subscript must apply to the whole sum, not
        // only its last summand.
        if (
            (p instanceof L.LeanGet ||
                p instanceof L.LeanGetElemQue ||
                p instanceof L.LeanGetElemQuote) &&
            p.args?.[0] === this
        ) return true;
        return false;
    }

    isBigOperatorScopeBody() {
        const p = this.parent;
        return Boolean(
            (p instanceof L.LeanBigOperator && p.scope === this) ||
            (p instanceof L.LeanArgsNewLineSeparated &&
                p.parent instanceof L.LeanBigOperator &&
                p.parent.scope === p &&
                p.args.length === 1 &&
                p.args[0] === this)
        );
    }

    isLatexArgAscription() {
        // `(( (e : T₁) : T₂ ))` — the `++` / `*` operand is often a parenthesis
        // whose own arg is another parenthesis, not the colon. Unwrap those
        // grouping parentheses so the nested cast is still one term cast.
        const arg = this.latexContentArg();
        if (!(arg instanceof L.LeanColon)) return false;
        if (arg.isZeroOneTensor()) return false;
        if (arg.lhs instanceof LeanBrace) return false;
        if (arg.rhs instanceof L.LeanToken && arg.rhs.text === 'Bool') return false;
        // Anonymous Prop binder `(_ : i ≠ j)`: keep the hypothesis type; do not collapse to `_`.
        if (
            arg.lhs instanceof L.LeanToken &&
            arg.lhs.text === '_' &&
            arg.rhs.isProp({})
        ) return false;
        // `(n : ℤ).toNat`, `((n : ℤ) + 1 - (l : ℤ)).toNat`: `.toNat` is the ℤ
        // projection. `n` and `l` are `ℕ`, so the cast is the receiver type.
        if (this.feedsToNat()) return false;
        const p = this.parent;
        // Binder of a lambda (`fun s (_ : Iic 0) => s`, `fun (i : Fin n) => …`):
        // the type is part of the binder. A cast in the body (`=> (e : T)`) is not.
        if (p instanceof L.LeanRightarrow || p instanceof L.Lean_mapsto) {
            if (p.lhs === this) return false;
            if (
                p.lhs instanceof L.LeanArgsSpaceSeparated &&
                p.lhs.args.includes(this)
            ) return false;
            return true;
        }
        if (
            p instanceof L.LeanArgsSpaceSeparated &&
            (p.parent instanceof L.LeanRightarrow || p.parent instanceof L.Lean_mapsto) &&
            p.parent.lhs === p && p.parent.parent instanceof L.LeanFun
        ) return false;
        // A declaration telescope `(A : T)` sits in `name (A : T) : …`. That is a
        // binder, not a function argument, so the type stays. The signature colon
        // belongs to a declaration header (`:=`, `where`, or equation arms); a
        // term ascription `(f … (arg : T) : U)` has its colon inside a parenthesis.
        const signature = p.parent?.parent;
        if (
            p instanceof L.LeanArgsSpaceSeparated &&
            p.parent instanceof L.LeanColon &&
            p.parent.lhs === p &&
            ((signature instanceof L.LeanAssign && signature.lhs === p.parent) ||
                (signature instanceof L.LeanWhere && signature.lhs === p.parent) ||
                (signature instanceof L.LeanDeclarationEquations &&
                    signature.args?.[0] === p.parent))
        ) return false;
        // A three-part slice nests its first two bounds in the left colon.
        if (p instanceof L.LeanColon) {
            let slice = p;
            while (slice.parent instanceof L.LeanColon && slice.parent.lhs === slice)
                slice = slice.parent;
            if (slice.isSliceIndex()) return true;
        }
        // Term cast `(e : T)` in expression position: show only `e` (any T — token or
        // structured). This covers `(e : T).method` and a function argument `f (e : T)`.
        // Binders keep ascriptions (paren parent is the binder construct).
        if (
            p instanceof L.LeanArgsSpaceSeparated ||
            p instanceof L.LeanArgsCommaSeparated ||
            // `(e : T)` continued on a new line is the LHS of the indented
            // application/operator chain (`LeanArgsIndented`), not a binder.
            (p instanceof L.LeanArgsIndented && p.lhs === this) ||
            // `(Matrix.hstack … : T)\n  / d`: a line of a `def` / `let` body
            // (`LeanArgsNewLineSeparated` as the assignment RHS), not a binder.
            (p instanceof L.LeanArgsNewLineSeparated &&
                p.parent instanceof L.LeanAssign &&
                p.parent.rhs === p) ||
            p instanceof L.LeanGet ||
            p instanceof L.LeanGetElemQue ||
            p instanceof L.LeanGetElemQuote ||
            p instanceof L.LeanRelational ||
            p instanceof L.LeanArithmetic ||
            p instanceof L.LeanUnaryArithmetic ||
            // `(A : ℝ* ^ [n, n]).exp` — a receiver cast is not part of the projection.
            // `.toNat` is excluded above (`feedsToNat`).
            p instanceof L.LeanProperty ||
            // `if` / `then` / `else` branches are expressions (`(0 : ℝ*)`).
            p instanceof L.LeanIte ||
            // `(𝟙[n, n] : Matrix …).band_part` — `band_part` is already valid on 𝟙.
            this.projectionValidWithoutCast() ||
            // `append_row_left \n (V : Matrix …) \n …` — a cast passed as an argument.
            this.isApplicationArgument()
        ) return true;
        // Big-operator body: elide only in scope position —
        // a parenthesized binder (`sum (i : Fin n), ...`) keeps its type ascription.
        if (this.isBigOperatorScopeBody()) return true;
        // Standalone / `:=` imply: `(P[...](...) : R)` drop outer cast.
        if (
            arg.rhs instanceof L.LeanToken &&
            (arg.rhs.text === 'ℝ' || arg.rhs.text === 'Real') &&
            LeanParenthesis.isProbExpectAscriptionSubject(arg.lhs)
        ) return true;
        return false;
    }

    /**
     * `f \n (e : T) \n arg` under `:=`. Not the lemma telescope
     * (`lemma main \n (h : P) : …`), whose indented parent is the result colon.
     */
    isApplicationArgument() {
        const p = this.parent;
        if (!(p instanceof L.LeanArgsNewLineSeparated)) return false;
        // `append_row_left \n (cast) \n arg` — the function is the indented lhs.
        // The cast is often args[0] of the newline list, not the function head.
        let list = p;
        while (list.parent instanceof L.LeanArgsNewLineSeparated) list = list.parent;
        const ind = list.parent;
        if (!(ind instanceof L.LeanArgsIndented) || ind.rhs !== list) return false;
        // Lemma telescope `lemma main \n (h : P) : …`.
        if (ind.parent instanceof L.LeanColon) return false;
        const fun = ind.lhs;
        if (fun instanceof LeanParenthesis && fun.latexContentArg() instanceof L.LeanColon)
            return false;
        return true;
    }

    /**
     * Dot projection that does not need the cast: `band_part` on `𝟙`.
     * A cast that changes the receiver (`(n : ℤ).toNat`) is not this.
     */
    projectionValidWithoutCast() {
        const p = this.parent;
        if (!(p instanceof L.LeanProperty)) return false;
        if (!(p.rhs instanceof L.LeanToken) || p.rhs.text !== 'band_part') return false;
        let subj = this.latexContentArg().lhs;
        while (subj instanceof LeanParenthesis && !(subj.arg instanceof L.LeanColon))
            subj = subj.arg;
        const head = subj instanceof L.LeanGet ? subj.args?.[0] : subj;
        return head instanceof L.LeanToken && head.text === '𝟙';
    }

    /**
     * This cast is the direct receiver of `.toNat` (`(n : ℤ).toNat`). Casts
     * nested inside the receiver's arithmetic
     * (`((n : ℤ) + 1 - (l : ℤ)).toNat`) are an expression-position cast like
     * any other and are elided: the projection already marks the ℤ context.
     */
    feedsToNat() {
        let n = this.parent;
        while (n instanceof LeanParenthesis) n = n.parent;
        return (
            n instanceof L.LeanProperty &&
            n.lhs instanceof LeanParenthesis &&
            n.rhs instanceof L.LeanToken &&
            n.rhs.text === 'toNat'
        );
    }

    peelLatexCoe() {
        const inner = this.arg.peelLatexCoe();
        if (inner !== this.arg) return inner;
        return this;
    }

    peelParen() {
        if (this.arg instanceof L.LeanColon) return this;
        return this.arg.peelParen();
    }

    peelGroup() {
        return this.arg.peelGroup();
    }

    regexp() {
        return this.arg.regexp();
    }

    /**
     * `LeanArgsIndented` under `LeanStatements` prepends its indent only to this node's line; multiline
     * `arg` (e.g. `by` / tactic block) keeps smaller absolute indents, so the next parse sees a dedent
     * before `(` closes and drops the proof body. Pad continuation lines by the parent indent.
     */
    strArgs() {
        const arg = this.arg;
        if (this.is_indented() && this.parent instanceof L.LeanArgsIndented && this.parent.indent > 0) {
            const s = String(arg);
            if (s.includes('\n')) {
                const pad = this.parent.indent;
                const lines = s.split('\n');
                const bumped = lines.map((line, i) => {
                    if (i === 0 || line === '') return line;
                    return ' '.repeat(pad) + line;
                });
                return [bumped.join('\n')];
            }
        }
        if (leanParenthesisLemmaAssignByMultilineClose(this)) {
            return [String(arg).replace(/\n+$/, '')];
        }
        return [arg];
    }

    strFormat() {
        if (leanParenthesisLemmaAssignByMultilineClose(this)) {
            const asn = this.parent;
            const pad = ' '.repeat((asn.indent ?? 0) + 2);
            return super.strFormat(`%s\n${pad}`);
        }
        return super.strFormat();
    }

    toColor() {
        let n = (this.arg.level ?? 0) & 7;
        const b = '9f'[n & 1];
        n >>= 1;
        const g = '9f'[n & 1];
        n >>= 1;
        const r = '9f'[n & 1];
        // The color box is text mode. A nested `\\colorbox{…}{$…$}` whose `$`
        // sits inside this box's `$` closes the outer math, so the highlight
        // runs past `\\right` (a `(Fin d_z)` box swallows `ℝ : Matrix`).
        // Keep `\\left` / `\\right` in the ambient math; the `$` closes on this
        // parenthesis alone.
        return `\\mathord{\\left({\\colorbox{#${r}${g}${b}}{$%s$}}\\right)}`;
    }

}

export class LeanAngleBracket extends LeanPairedGroup {
    static { this.register(); }

    get stack_priority() {
        return 10;
    }
    get operator() {
        return ['⟨', '⟩'];
    }

    is_indented() {
        const p = this.parent;
        return !(p instanceof L.Lean_mapsto || 
            p instanceof L.LeanAssign || 
            p instanceof L.LeanTactic || 
            p instanceof L.LeanArgsSpaceSeparated || 
            p instanceof L.LeanRelational || 
            p instanceof L.LeanRightarrow || 
            p instanceof L.LeanColon || 
            p instanceof L.LeanArgsCommaSeparated ||
            p instanceof L.LeanCond | 
            p instanceof L.LeanWith ||
            p instanceof LeanAngleBracket
        );
    }

    latexFormat() {
        return '\\langle {%s} \\rangle';
    }

    push_token(word) {
        const level = this.level;
        const newTok = new L.LeanToken(word, this.indent, level);
        this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, newTok], this.indent, level));
        return newTok;
    }

    strArgs() {
        return [this.arg];
    }

    tokens_comma_separated() {
        const a = this.arg;
        if (a instanceof L.LeanArgsCommaSeparated) return a.tokens_comma_separated();
        return [a];
    }
}

/**
 * Body of a top-level `attribute [...] target` command. Keeps the attribute
 * entries as literal syntax (words like `instance` / `ext` / `local` must not
 * be reinterpreted) while sharing bracket formatting with `LeanBracket`.
 */
export class LeanAttributeList extends LeanPairedGroup {
    static { this.register(); }

    is_Expr() {
        return false;
    }

    latexFormat() {
        return '\\left[ {%s} \\right]';
    }

    latexArgs(syntax = null) {
        const render = (node) => {
            if (!node) return '';
            if (node instanceof L.LeanArgsSpaceSeparated)
                return node.args
                    .filter((a) => !(a instanceof L.LeanCaret))
                    .map((a) => `{${render(a)}}`)
                    .join('\\ ');
            if (node instanceof L.LeanArgsCommaSeparated)
                return node.args
                    .filter((a) => !(a instanceof L.LeanCaret))
                    .map((a) => `{${render(a)}}`)
                    .join(', ');
            if (node instanceof L.LeanParenthesis)
                return `\\left(${render(node.arg)}\\right)`;
            return node.toLatex(syntax);
        };
        return [render(this.arg)];
    }

    get operator() {
        return '[]';
    }

    get stack_priority() {
        return 17;
    }

    push_right(funcName) {
        if (funcName === 'LeanBracket' || funcName === this.constructor.name) {
            this.is_closed = true;
            if (this.arg instanceof L.LeanCaret && Lean.currentLine === this.line)
                this.arg.line = this.line;
            return this;
        }
        return super.push_right(funcName);
    }

    strArgs() {
        return [this.arg];
    }

    /** Comma-separated attribute entries; each entry is its whitespace-separated parts. */
    get attributeItems() {
        const splitTopLevel = (text, separator) => {
            const out = [];
            let buf = '';
            let depth = 0;
            let quoted = false;
            for (let i = 0; i < text.length; i++) {
                const ch = text[i];
                if (quoted) {
                    buf += ch;
                    if (ch === '`') quoted = false;
                    continue;
                }
                if (ch === '`') {
                    quoted = true;
                    buf += ch;
                    continue;
                }
                if (ch === '(') depth++;
                else if (ch === ')') depth = Math.max(0, depth - 1);
                if (depth === 0 && !quoted && (separator === ',' ? ch === ',' : /\s/.test(ch))) {
                    if (separator === ',') {
                        if (buf.trim()) out.push(buf.trim());
                        buf = '';
                    } else if (buf) {
                        out.push(buf);
                        buf = '';
                    }
                    continue;
                }
                buf += ch;
            }
            if (buf.trim()) out.push(separator === ',' ? buf.trim() : buf);
            return out;
        };
        const text = String(this.arg).trim();
        if (!text) return [];
        return splitTopLevel(text, ',').map((item) => splitTopLevel(item, ' '));
    }
}

/**
 * Square brackets. Declaration order matches the reference `LeanBracket` class: virtual `stack_priority` /
 * `operator`, `is_Expr`, `latexFormat`, `push_right`, `strArgs`. `toString` is a JS-only indent tweak when the
 * parent is `LeanModule` (no separate method in the reference class).
 */
export class LeanBracket extends LeanPairedGroup {
    // Literal separators own their whitespace. A line break here is not an
    // indented application or a new statement.
    static takeSpace(parser) {
        const start = parser.start_idx + 1;
        const {tokens} = parser;
        let end = start;
        while (tokens[end] === ' ' || tokens[end] === '\n') end++;
        if (end === start) return '';
        parser.start_idx = end - 1;
        return tokens.slice(start, end).join('');
    }

    static withLeadingSpace(parser) {
        const {tokens, start_idx} = parser;
        let start = start_idx;
        while (tokens[start - 1] === ' ') start--;
        // Empty cells already attached their whitespace to the preceding delimiter.
        if (['[', ',', ';', '\n'].includes(tokens[start - 1])) start = start_idx;
        return tokens.slice(start, start_idx + 1).join('');
    }

    static afterSeparator(caret, parser) {
        const list = caret?.parent;
        if (!(list instanceof L.LeanArgsCommaSeparated || list instanceof L.LeanSemicolon)) return caret;
        const bracket = list.parent instanceof L.LeanSemicolon ? list.parent.parent : list.parent;
        if (bracket instanceof LeanBracket && bracket.parent instanceof L.LeanNot) {
            const separator = LeanBracket.withLeadingSpace(parser) + LeanBracket.takeSpace(parser);
            (list.literalSeparators ??= []).push(separator);
        }
        return caret;
    }

    argFormat() {
        return (this.leadingSpace ?? '') + '%s' + (this.trailingSpace ?? '');
    }

    static { this.register(); }

    is_Expr() {
        return false;
    }

    latexFormat() {
        return '\\left[ {%s} \\right]';
    }

    get operator() {
        return '[]';
    }

    insert_newline(caret, newline_count, indent, next) {
        if (next === ']' && this.parent instanceof L.LeanNot && this.parent.isBracketNotation) {
            this.trailingSpace = '\n'.repeat(newline_count) + ' '.repeat(indent);
            return caret;
        }
        if (this.indent <= indent && caret === this.arg) {
            if (this.indent === indent) {
                if (next != ']')
                    indent = this.indent + 2;
            }
            return this.push_args_indented(indent, newline_count, false);
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    /**
     * On `]`: promote Fin-index sugar to `LeanStack` (bound + body scope).
     *
     * - Tensor: `[i < n] body` → `LeanStack(Lean_lt, body)`; nested
     *   `[i < n] [j < n] body` → `LeanStack(lt_i, LeanStack(lt_j, body))`.
     * - Matrix (`Syntax/LinearAlgebra/Matrix/Notation.lean` → `Matrix.ofFun`):
     *   `[i < n, j < n] body` → `LeanStack(ArgsCommaSeparated(lt_i, lt_j), body)`.
     *   Indented body (e.g. lemma imply) lands in `stack.scope` as
     *   `LeanArgsNewLineSeparated`, not as a sibling under `LeanArgsIndented`
     *   wrapping a leftover `LeanBracket`.
     *   Pre-fix shape (do not regress): `ArgsIndented(Bracket(Comma(lt,lt)), body)`.
     */
    push_right(funcName) {
        if (funcName === this.constructor.name) {
            if (this.parent instanceof L.LeanNot) {
                super.push_right(funcName);
                return this.parent.parent instanceof L.LeanNot && this.parent.parent.isBracketNotation ? this.parent.parent : this.parent;
            }
            let binder = null;
            const {arg} = this;
            if (arg instanceof L.Lean_lt && arg.lhs instanceof L.LeanToken)
                binder = arg;
            else if (arg instanceof L.LeanArgsSpaceSeparated) {
                const siblings = arg.args.filter((x) => !(x instanceof L.LeanCaret));
                if (siblings.length === 1 && siblings[0] instanceof L.Lean_lt && siblings[0].lhs instanceof L.LeanToken)
                    binder = siblings[0];
            } else if (arg instanceof L.LeanArgsCommaSeparated) {
                // Matrix `[i < m, j < n]`: exactly two `ident < term` (not a general list).
                const parts = arg.args.filter((x) => !(x instanceof L.LeanCaret));
                if (
                    parts.length === 2 &&
                    parts.every((p) => p instanceof L.Lean_lt && p.lhs instanceof L.LeanToken)
                )
                    binder = arg;
            }
            if (binder) {
                this.arg = binder;
                binder.parent = this;
                const {level} = this;
                const stack = new L.LeanStack(binder, this.indent, level);
                const scope = new L.LeanCaret(this.indent, level);
                stack.scope = scope;
                this.parent.replace(this, stack);
                return scope;
            }
            const big = this.parent;
            if (
                (big instanceof L.Lean_lim || big instanceof L.Lean_partial || big instanceof L.Lean_nabla) &&
                big.bound === this &&
                !big.scope
            ) {
                big.bound = this.arg;
                const scope = new L.LeanCaret(this.indent, this.level);
                big.scope = scope;
                return scope;
            }
        }
        return super.push_right(funcName);
    }

    /** Like `LeanAngleBracket.push_token`: after `]` the caret is this node; splice a following identifier (e.g. `[i] X[i]'`). */
    push_token(word) {
        const level = this.level;
        const newTok = new L.LeanToken(word, this.indent, level);
        const pow = this.parent;
        if (pow instanceof L.LeanPow && pow.rhs === this) {
            const grandparent = pow.parent;
            const wrapper = new L.LeanArgsSpaceSeparated([pow, newTok], this.indent, level);
            grandparent.replace(pow, wrapper);
            return newTok;
        }
        this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, newTok], this.indent, level));
        return newTok;
    }

    get stack_priority() {
        return 17;
    }

    strArgs() {
        return [this.arg];
    }
}

export class LeanBrace extends LeanPairedGroup {
    static { this.register(); }

    /**
     * `{a}` → `{Brace: [a]}`; `{a, b, …}` (a `LeanArgsCommaSeparated` body) →
     * `{Brace: [a, b, …]}`. Overrides `LeanUnary.toJSON`, which unwraps the brace.
     */
    toJSON(ctx = { leaves: new Map() }) {
        const inner = this.arg ?? this.args?.[0];
        if (!inner) return { [this.pathToken]: [] };
        const parts = inner instanceof L.LeanArgsCommaSeparated ? inner.args : [inner];
        return { [this.pathToken]: parts.map((a) => a.toJSON(ctx)).filter((s) => s !== "") };
    }

    /**
     * Structure-instance literal written with its first field on the `{` line and the other fields on
     * the following lines (Lean `sepByIndent`: every field starts in the first field's column):
     *     { toFun := f
     *       invFun := g }
     * `inline` is set once the body became a `LeanStatements` (`structInst`); it is printed `{ … }` with the
     * first field right after `{ `, so the continuation lines keep the first field's column.
     * @type {boolean | undefined}
     */
    inline = undefined;

    /** Column of a `}` written on its own line after an `inline` body. @type {number | undefined} */
    closeIndent = undefined;

    /** A field (`x := v`), or a comma list of fields ending in a comma (`a := 1, b := 2,`). */
    static isStructInstField(node) {
        const {LeanAssign, LeanArgsCommaSeparated, LeanCaret} = L;
        if (node instanceof LeanAssign) return true;
        return (
            node instanceof LeanArgsCommaSeparated &&
            node.args.some((a) => a instanceof LeanAssign) &&
            node.args.every((a) => a instanceof LeanAssign || a instanceof LeanCaret)
        );
    }

    /** Parent that holds structure-instance fields: a brace, a `{ s with … }` update, or a `structInst` body. */
    static isStructInstOwner(node) {
        const {LeanStatements, LeanWith} = L;
        return (
            node instanceof LeanBrace ||
            (node instanceof LeanWith && node.isStructUpdate()) ||
            (node instanceof LeanStatements && node.structInst === true)
        );
    }

    /**
     * Turn the single field `current` of `owner` (a brace or a `with` update) into a `structInst` body at the
     * continuation column `indent`; returns the caret of the new line.
     */
    static openStructInstBody(owner, current, newline_count, indent) {
        const {LeanStatements, LeanCaret} = L;
        current.indent = indent;
        const stmts = new LeanStatements([current], indent, current.level ?? owner.level);
        stmts.structInst = true;
        let out;
        for (let i = 0; i < Math.max(newline_count, 1); i++) stmts.push(out = new LeanCaret(indent, stmts.level));
        return [stmts, out];
    }

    /** `{ s with⏎ … }` / `{ s with a := 1⏎ … }` whose `with` got a multi-line body. */
    structUpdateWith() {
        const {LeanArgsSpaceSeparated, LeanWith, LeanStatements} = L;
        const a = this.arg;
        const w = a instanceof LeanArgsSpaceSeparated ? a.args[a.args.length - 1] : null;
        return w instanceof LeanWith && w.args[0] instanceof LeanStatements && w.args[0].structInst ? w : null;
    }

    /** Multi-line structure literal: printed with Lean's `{ … }` spacing. */
    isSpacedStructInst() {
        return this.inline === true || this.structUpdateWith() != null;
    }

    push_right(funcName) {
        // `}` on a later line than the last field keeps a line of its own.
        // `field }` on the field's last line does not.
        if (this.constructor.name === funcName && this.closeIndent === undefined && this.arg instanceof L.LeanStatements) {
            let last = null;
            for (let i = this.arg.args.length - 1; i >= 0; i--) {
                const a = this.arg.args[i];
                if (a instanceof L.LeanCaret || a.is_comment()) continue;
                last = a;
                break;
            }
            const end = last ? Lean.lastSourceLine(last) : -1;
            if (typeof Lean.currentLine === 'number' && end >= 0 && Lean.currentLine > end)
                this.closeIndent = this.indent;
        }
        return super.push_right(funcName);
    }

    insert_newline(caret, newline_count, indent, next) {
        if (this.indent <= indent && indent > this.indent && caret === this.arg && !(caret instanceof L.LeanCaret) &&
            !(caret instanceof L.LeanStatements) && LeanBrace.isStructInstField(caret)) {
            // first field on the `{` line, next field on the next line: keep its column (`indent`), not `this.indent + 2`
            const [stmts, out] = LeanBrace.openStructInstBody(this, caret, newline_count, indent);
            this.arg = stmts;
            this.inline = true;
            return out;
        }
        if (this.inline && indent === this.indent && next === '}' && this.closeIndent === undefined) {
            // `{ a := 1⏎ … b := 2⏎ }`: the closing brace on a line of its own
            this.closeIndent = indent;
            return caret;
        }
        if (this.indent <= indent) {
            if (caret instanceof L.LeanCaret) {
                if (indent === this.indent) {
                    indent = this.indent + 2;
                }
                caret.indent = indent;
                this.arg = new L.LeanStatements([caret], indent, caret.level);
                return caret;
            }
            if (indent > this.indent) {
                const newIndent = this.indent + 2;
                const current = this.arg;
                let stmts;
                if (current instanceof L.LeanStatements) {
                    stmts = current;
                } else {
                    current.indent = newIndent;
                    stmts = new L.LeanStatements([current], newIndent, current.level ?? this.level);
                    this.arg = stmts;
                }
                const out = new L.LeanCaret(newIndent, stmts.level);
                stmts.push(out);
                for (let i = 1; i < newline_count; i++)
                    stmts.push(new L.LeanCaret(newIndent, stmts.level));
                return out;
            }
            if (indent === this.indent) return caret;
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    is_Expr() {
        return false;
    }

    is_indented() {
        const p = this.parent;
        return !(p instanceof L.LeanQuantifier || 
            p instanceof L.LeanBinaryBoolean || 
            p instanceof L.LeanColon || 
            p instanceof L.LeanSetOperator || 
            p instanceof L.LeanTactic || 
            p instanceof L.LeanAssign || 
            p instanceof L.Lean_rightarrow || 
            p instanceof L.LeanArgsSpaceSeparated ||
            // `Name.{u}`: the universe brace is the field of a property, not its own line
            p instanceof L.LeanProperty ||
            // `⟨{ toFun := … }, e⟩` / `({ … }, n)`: an inline brace, not a line of its own (was `⟨    {`)
            p instanceof L.LeanArgsCommaSeparated ||
            p instanceof LeanPairedGroup
        );
    }

    /** `{x : α // p}` / `{x // p}` — see `LeanFDiv.isSubtypeSep`. */
    isSubtypeLit() {
        const a = this.arg;
        if (a instanceof L.LeanFDiv) return a.isSubtypeSep();
        if (!(a instanceof L.LeanColon)) return false;
        let n = a.rhs;
        while (n instanceof L.LeanBinary && !(n instanceof L.LeanFDiv)) n = n.rhs;
        return n instanceof L.LeanFDiv && n.isSubtypeSep();
    }

    strFormat(format) {
        if (format == null && this.isSubtypeLit()) return '(Subtype (fun %s))';
        if (!this.isSpacedStructInst()) return super.strFormat(format);
        format = format || this.argFormat();
        const c = this.is_closed;
        const close = this.closeIndent !== undefined ? `\n${' '.repeat(this.closeIndent)}}` : ' }';
        if (c) return `{ ${format}${close}`;
        if (c == null) return `{ ${format}`;
        return `${format}${close}`;
    }

    latexFormat() {
        return '\\left\\{ {%s} \\right\\}';
    }

    get operator() {
        return '{}';
    }

    get stack_priority() {
        return 17;
    }
}

export class LeanStrictImplicit extends LeanBrace {
    static { this.register(); }

    get operator() {
        return '⦃⦄';
    }
}

export class LeanAbs extends LeanPairedGroup {
    static { this.register(); }

    /** `|x|` keeps its head: `{Abs: [x]}` instead of unwrapping to `x`. */
    toJSON(ctx = { leaves: new Map() }) {
        const inner = this.arg ?? this.args?.[0];
        return { [this.pathToken]: [inner ? inner.toJSON(ctx) : ""] };
    }

    get operator() {
        return '||';
    }
    get stack_priority() {
        return 17;
    }
    insert_bar(caret, prevToken, next) {
        return this.push_right('LeanAbs');
    }
    latexFormat() {
        return '\\left| {%s} \\right|';
    }
}

export class LeanNorm extends LeanPairedGroup {
    static { this.register(); }

    /** `‖x‖` keeps its head as `{Norm: [x]}` instead of unwrapping to `x`. */
    toJSON(ctx = { leaves: new Map() }) {
        const inner = this.arg ?? this.args?.[0];
        return { [this.pathToken]: [inner ? inner.toJSON(ctx) : ""] };
    }

    get stack_priority() {
        return 17;
    }
    /** `‖x‖ₑ` — subscript glued to the closing bar (`enorm`). */
    subscript = '';

    get operator() {
        return ['‖', '‖' + (this.subscript || '')];
    }
    latexFormat() {
        const name = this.subscript ? L.LeanToken.subscript[this.subscript] : '';
        const sub = name ? `_{${name}}` : '';
        return `\\left\\lVert {%s} \\right\\rVert${sub}`;
    }
}

/** Inner product `⟪x, y⟫` (Mathlib `inner` notation). */
export class LeanInner extends LeanPairedGroup {
    static { this.register(); }

    static input_priority = 72;

    /** `⟪x, y⟫` keeps its head as `{Inner: [x, y]}` instead of unwrapping. */
    toJSON(ctx = { leaves: new Map() }) {
        const inner = this.arg ?? this.args?.[0];
        if (!inner) return { [this.pathToken]: [] };
        const parts = inner instanceof L.LeanArgsCommaSeparated ? inner.args : [inner];
        return { [this.pathToken]: parts.map((a) => a.toJSON(ctx)).filter((s) => s !== "") };
    }

    get stack_priority() {
        return 10;
    }
    get operator() {
        return ['⟪', '⟫' + (this.field ?? '')];
    }
    latexFormat() {
        return '\\left\\langle {%s} \\right\\rangle';
    }
}

export class LeanCeil extends LeanPairedGroup {
    static { this.register(); }

    static input_priority = 72;

    /** `⌈x⌉` keeps its head as `{Ceil: [x]}` instead of unwrapping to `x`. */
    toJSON(ctx = { leaves: new Map() }) {
        const inner = this.arg ?? this.args?.[0];
        return { [this.pathToken]: [inner ? inner.toJSON(ctx) : ""] };
    }

    get stack_priority() {
        return 22;
    }
    get operator() {
        return ['⌈', this.nat ? '⌉₊' : '⌉'];
    }
    latexFormat() {
        return this.nat ? '\\left\\lceil {%s} \\right\\rceil_{+}' : '\\left\\lceil {%s} \\right\\rceil';
    }
}

export class LeanFloor extends LeanPairedGroup {
    static { this.register(); }

    static input_priority = 72;

    /** `⌊x⌋` keeps its head as `{Floor: [x]}` instead of unwrapping to `x`. */
    toJSON(ctx = { leaves: new Map() }) {
        const inner = this.arg ?? this.args?.[0];
        return { [this.pathToken]: [inner ? inner.toJSON(ctx) : ""] };
    }

    get stack_priority() {
        return 22;
    }
    get operator() {
        return ['⌊', this.nat ? '⌋₊' : '⌋'];
    }
    latexFormat() {
        return this.nat ? '\\left\\lfloor {%s} \\right\\rfloor_{+}' : '\\left\\lfloor {%s} \\right\\rfloor';
    }
}

export class LeanWhiteSquareBracket extends LeanPairedGroup {
    static { this.register(); }

    static input_priority = 72;

    /** `⟦x⟧` keeps its head as `{WhiteSquareBracket: [x]}` instead of unwrapping. */
    toJSON(ctx = { leaves: new Map() }) {
        const inner = this.arg ?? this.args?.[0];
        return { [this.pathToken]: [inner ? inner.toJSON(ctx) : ""] };
    }

    get stack_priority() {
        return 17;
    }
    get operator() {
        return ['⟦', '⟧'];
    }
    latexFormat() {
        return '\\left\\llbracket {%s} \\right\\rrbracket';
    }
}

export class LeanDoubleAngleQuotation extends LeanPairedGroup {
    static { this.register(); }

    is_Expr() {
        return false;
    }

    /** `«\sf{y}»` is a term-level node — never add its own indentation. */
    is_indented() {
        return false;
    }

    get stack_priority() {
        return 22;
    }
    get operator() {
        return ['«', '»'];
    }
    /**
     * Letter of an observed value `«\sf{w}»` (w one letter), or null.
     * @returns {string | null}
     */
    sfBoundLetter() {
        const inner = this.arg;
        if (!(inner instanceof L.LeanToken)) return null;
        const m = /^\\sf\{([A-Za-z])\}$/.exec(inner.text);
        return m ? m[1] : null;
    }

    /**
     * `«\sf{w}»` → a token whose text is `w` (for RV / sum matching).
     * LaTeX is `{\sf w}` (scoped; bare `\sf{w}` leaks in TeX), not this token.
     */
    boundValueLhs() {
        const letter = this.sfBoundLetter();
        if (letter) return new L.LeanToken(letter, this.indent, this.level);
        return null;
    }
    latexFormat() {
        if (this.sfBoundLetter()) return '{\\sf %s}';
        // Guillemet identifier (musical-note latex, etc.): emit inner as raw KaTeX.
        if (this.arg instanceof L.LeanToken) return '%s';
        return '{\\color{red}%s}';
    }
    latexArgs(syntax) {
        const letter = this.sfBoundLetter();
        if (letter) return [letter];
        // Bypass LeanToken.escapeSpecialsForLatex — inner is already latex source.
        if (this.arg instanceof L.LeanToken) return [this.arg.text];
        return super.latexArgs(syntax);
    }
}

/** Lean `‹p›` assumption term (look up a local of type `p`). */
export class LeanSingleAngleQuotation extends LeanPairedGroup {
    static { this.register(); }

    get stack_priority() {
        return 10;
    }
    get operator() {
        return ['‹', '›'];
    }
    latexFormat() {
        return '\\text{‹}{%s}\\text{›}';
    }
}
