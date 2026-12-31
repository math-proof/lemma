/**
 * Argument lists: space-, newline-, indented, comma-, semicolon-, and
 * comma-newline-separated (`LeanArgsSpaceSeparated` and the classes that
 * follow it up to `LeanTacticSyntax`).
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import {
    leanEvalPrefix,
    leanVarsGetitem,
    strStmt,
    leanIsInfixContinue,
    isMathVariable,
} from './utility.js';
import { LeanArgs, LeanBinary } from './abstract.js';
import { Lean } from './base.js';

const L = Lean.classes;

/** Named implicit arguments serialize as empty slots; omit them for universe heads. */
function pruneEmptyJsonSlots(node) {
    if (Array.isArray(node))
        return node.filter((item) => item !== "" && item != null).map(pruneEmptyJsonSlots);
    if (node && typeof node === 'object')
        return Object.fromEntries(Object.entries(node).map(([key, value]) => [key, pruneEmptyJsonSlots(value)]));
    return node;
}

export class LeanArgsSpaceSeparated extends LeanArgs {
    static { this.register(); }

    static input_priority = 80; // exp x ^ n where exp x evaluates first

    // Qualified calls take their indented arguments before a trailing infix binds.
    static continueQualifiedCall(parent, head, indent, newlineCount) {
        const app = head instanceof LeanArgsSpaceSeparated ? head : null;
        if (!((app ? app.args[0] : head) instanceof L.LeanProperty)) return null;
        const arg = new L.LeanCaret(indent, head.level).stampFollowingLine(newlineCount - 1);
        if (app) app.push(arg);
        else parent.replace(head, new LeanArgsSpaceSeparated([head, arg], head.indent, head.level));
        return arg;
    }
    constructor(args, indent, level, parent = null) {
        super(args, indent, level, parent);
        this.cache = null;
    }

    construct_prefix_tree() {
        const tokens = this.tokens_space_separated();
        return leanEvalPrefix(tokens, (arg) => arg.operand_count());
    }

    /**
     * `obj.attribute a b` → `{Attribute: [obj?, a, b]}` (a capitalised multi-letter
     * object is a namespace and is dropped; a variable or compound object is kept). `Finset.range n` → `{Range: [n]}` for a capitalised
     * token head. A multi-letter token head keeps its capitalised name regardless of
     * source casing: `range n` → `{Range: [n]}`.
     *
     * Variable and compound applications use juxtaposition `[head, ...rest]`.
     * Visit the head first so it shares leaf numbering and binder scope with the arguments.
     */
    toJSON(ctx = { leaves: new Map() }) {
        const head = this.args[0];
        const rest = () => this.args.slice(1).map((arg) => arg.toJSON(ctx));
        if (head instanceof L.LeanProperty) {
            if (head.isUniverseApplication) {
                return {
                    [head.lhs.text]: pruneEmptyJsonSlots(rest()),
                };
            }
            if (head.fieldName) {
                const obj = head.lhs;
                // `Foo.bar x` — a namespace/class receiver (capitalised multi-letter)
                // is dropped. A variable (`x.bar y`) or compound (`(F x).bar y`)
                // receiver is a real first argument.
                const objJson = obj && !L.LeanProperty.isNamespace(obj) ? obj.toJSON(ctx) : null;
                return { [head.pathToken]: objJson !== null ? [objJson, ...rest()] : rest() };
            }
            return "_";
        }
        if (head instanceof L.LeanToken) {
            const raw = head.text || "";
            if (!raw || raw.startsWith("_")) return "_";
            if (!isMathVariable(raw) && !ctx.binders?.includes(raw))
                return { [raw.charAt(0).toUpperCase() + raw.slice(1)]: rest() };
        }
        if (head) {
            const headJson = head.toJSON(ctx);
            if (headJson == null || (typeof headJson === "string" && !/^[?$]\d+$/.test(headJson))) return "_";
            const args = rest().filter((arg) => arg !== "" && arg != null);
            return args.length ? [headJson, ...args] : headJson;
        }
        return "_";
    }

    get stack_priority() {
        if (this.parent instanceof L.LeanBracket || (L.LeanVecNotation && this.parent instanceof L.LeanVecNotation))
            return 17;
        if (
            this.parent instanceof LeanArgsCommaSeparated &&
            this.parent.parent instanceof L.LeanGet
        )
            return 18;
        if (
            this.parent instanceof L.LeanGet ||
            this.parent instanceof L.LeanGetElemQue ||
            this.parent instanceof L.LeanGetElemQuote
        )
            return 18;
        return 80;
    }

    peelGroup() {
        return this.args.length === 1 ? this.args[0].peelGroup() : this;
    }

    /**
     * @param {Record<string, unknown>} vars
     * @param {Lean} arg
     * @returns {unknown}
     */
    get_type(vars, arg) {
        if (arg instanceof L.LeanToken) return vars[arg.text] ?? '';
        if (arg instanceof LeanArgsSpaceSeparated) {
            const segs = arg.args.map((a) => this.get_type(vars, a)).map((x) => String(x ?? ''));
            return leanVarsGetitem(vars, segs);
        }
        return '';
    }

    /**
     * `A.hstack B` or `Tensor.hstack A B` → `[A, B]`. Named implicit arguments
     * such as `(m := n)` on `Matrix.hstack` are not operands.
     * @returns {Lean[] | null}
     */
    hstackBlocks() {
        const func = this.args[0];
        if (!(func instanceof L.LeanProperty) || !(func.rhs instanceof L.LeanToken) || func.rhs.text !== 'hstack')
            return null;
        const rest = this.args.slice(1).filter((arg) => !this.isNamedImplicitArg(arg));
        if (rest.length === 1) return [func.lhs, rest[0]];
        if (rest.length === 2) return rest;
        return null;
    }

    /**
     * Function head name and operands of a stack builder (`hstack` / `vstack`), in the bare (`hstack A B`), namespace
     * (`Matrix.hstack A B`), or method (`A.hstack B`) form. Named implicit arguments
     * (`Matrix.hstack (m := n) (n := k) A B`) are skipped before matching the operands.
     * Null when this application is not a stack builder.
     * @returns {{ name: string, operands: Lean[] } | null}
     */
    stackOperands() {
        const func = this.args[0];
        const rest = this.args.slice(1).filter((arg) => !this.isNamedImplicitArg(arg));
        let name = null;
        let operands;
        if (func instanceof L.LeanToken) {
            name = func.text;
            operands = rest;
        } else if (func instanceof L.LeanProperty && func.rhs instanceof L.LeanToken) {
            name = func.rhs.text;
            if (rest.length === 1) operands = [func.lhs, rest[0]];
            else if (rest.length === 2) operands = rest;
            else return null;
        } else {
            return null;
        }
        if (name !== 'hstack' && name !== 'vstack') return null;
        return { name, operands };
    }

    /**
     * Block-matrix cells of a stack builder, matching the Def printer's `blockCells`:
     * `hstack X₁ … Xₙ` → one row `[X₁, …, Xₙ]`; `vstack Y₁ … Yₘ` → the rows of each
     * `Yᵢ` stacked, so `vstack (hstack A B) (hstack C D)` → `[[A, B], [C, D]]`.
     * @returns {Lean[][] | null}
     */
    stackBlockSpec() {
        const stack = this.stackOperands();
        if (!stack) return null;
        const rowsOf = (node) => {
            const inner = node instanceof L.LeanParenthesis ? node.arg : node;
            const spec = inner instanceof L.LeanArgsSpaceSeparated ? inner.stackBlockSpec() : null;
            return spec ?? [[node]];
        };
        if (stack.name === 'hstack') {
            const row = [];
            for (const op of stack.operands) {
                const rows = rowsOf(op);
                if (rows.length === 1) row.push(...rows[0]);
                else row.push(op);
            }
            return [row];
        }
        const rows = [];
        for (const op of stack.operands) rows.push(...rowsOf(op));
        return rows;
    }

    /** A stack builder is a block matrix. */
    matrixLatexSpec() {
        return this.stackBlockSpec() ?? super.matrixLatexSpec();
    }

    insert(caret, func, type) {
        const last = this.args[this.args.length - 1];
        // `for x in xs` / `for x in (← …)`: `in` is a modifier, so it would
        // otherwise bubble out of this list, drop the collection, and (when the
        // collection starts with `(` or `#[`) spill the rest of the declaration
        // as a module-level `LeanArgsSpaceSeparated`. Attach `LeanIn` here the
        // same way `let x in e` does on `LeanLet`.
        if (
            last === caret &&
            !(caret instanceof L.LeanCaret) &&
            (type !== 'modifier' || func === 'LeanIn')
        ) {
            const c = new L.LeanCaret(this.indent, caret.level);
            const Ctor = typeof func === 'string' ? L[func] : func;
            this.push(new Ctor(c, c.indent, c.level));
            return c;
        }
        if (this.parent) return this.parent.insert(this, func, type);
    }

    insert_colon(caret) {
        for (let n = caret; n.parent; n = n.parent) {
            const p = n.parent;
            if (p instanceof L.LeanIte && p.if === n) {
                const c = new L.LeanCaret(caret.indent, caret.level);
                caret.parent.replace(caret, new L.LeanColon(caret, c, caret.indent, caret.level));
                return c;
            }
        }
        return caret.push_binary(L.LeanColon);
    }

    insert_unary(caret, func) {
        const funcName = typeof func === 'string' ? func : func?.name;
        // `∫ ω, G * ∫ z, g z ∂(K) ∂μ` — the inner integral already has its
        // measure. The next `∂` is the outer integral's measure, not another
        // factor of the inner one.
        if (funcName === 'Lean_partial' && caret instanceof L.Lean_partial) {
            let inner = caret.parent;
            while (inner && !(inner instanceof L.Lean_int && inner.measurePartial() === caret)) inner = inner.parent;
            if (inner) {
                let outer = inner.parent;
                while (outer && !(outer instanceof L.Lean_int)) outer = outer.parent;
                if (outer?.scope) {
                    const host = outer.scope;
                    const c = new L.LeanCaret(host.indent, host.level);
                    const partial = new L.Lean_partial(c, host.indent, host.level);
                    if (host instanceof LeanArgsSpaceSeparated) host.push(partial);
                    else outer.scope = new LeanArgsSpaceSeparated([host, partial], host.indent, host.level);
                    return c;
                }
            }
        }
        const last = this.args[this.args.length - 1];
        if (last !== caret) throw new Error(`insert_unary is unexpected for ${this.constructor.name}`);
        const {indent} = this;
        const Ctor = typeof func === 'string' ? L[func] : func;
        if (caret instanceof L.LeanCaret) {
            // `⟨-, hq⟩` reuses the bracket caret. The hole is the `-` line.
            if (Lean.currentLine != null && typeof caret.line === 'number' && caret.line < Lean.currentLine)
                caret.line = Lean.currentLine;
            this.replace(caret, new Ctor(caret, caret.indent, caret.level));
            return caret;
        }
        const c = new L.LeanCaret(indent, caret.level);
        this.push(new Ctor(c, indent, this.level));
        return c;
    }

    insert_word(caret, word) {
        if (caret instanceof L.LeanCaret) return caret.push_token(word);
        const newTok = new L.LeanToken(word, this.indent, caret.level);
        this.push(newTok);
        return newTok;
    }

    push_post_unary(funcName) {
        const last = this.args[this.args.length - 1];
        if (!(last instanceof L.LeanCaret) && last != null) {
            // A postfix operator (`ᵀ`, `²`, `⁻¹`, …) right after the final argument binds to
            // that argument only: `f x yᵀ` parses as `f x (yᵀ)`, not `(f x y)ᵀ`.
            const Ctor = L[funcName];
            const created = new Ctor(last, last.indent, last.level);
            this.replace(last, created);
            return created;
        }
        return super.push_post_unary(funcName);
    }

    is_Abs() {
        const args = this.args;
        const func = args[0];
        return func instanceof L.LeanToken && args.length === 2 && func.text === 'abs';
    }

    /** `inner 𝕜 x y` (or legacy `inner x y`) → `⟪x, y⟫`; returns `[x, y]` or null. */
    innerOperands() {
        const args = this.args;
        const func = args[0];
        const isInner = func instanceof L.LeanToken ? func.text === 'inner'
            : func instanceof L.LeanProperty && func.rhs instanceof L.LeanToken && func.rhs.text === 'inner' &&
                func.lhs instanceof L.LeanToken && func.lhs.text === 'Inner';
        if (!isInner) return null;
        if (args.length === 4) return [args[2], args[3]];
        if (args.length === 3) return [args[1], args[2]];
        return null;
    }

    /**
     * `JointRandomSymbol x y` is the body of the coercion `↑(x, y)` (`Function.coeProdPi*`,
     * joint_rv), i.e. the tuple `(x, y)` of random variables: its components,
     * right-nested chains flattened (`JointRandomSymbol x (JointRandomSymbol y z)` ↦ `[x, y, z]`, rendered `(x, y, z)`).
     * @returns {Lean[] | null}
     */
    jointRandomSymbolOperands() {
        const isJoint = (n) =>
            n instanceof LeanArgsSpaceSeparated && n.args.length === 3 &&
            n.args[0] instanceof L.LeanToken && n.args[0].text === 'JointRandomSymbol';
        if (!isJoint(this)) return null;
        const ops = [this.args[1]];
        let rest = this.args[2];
        while (rest instanceof L.LeanParenthesis && isJoint(rest.arg)) {
            ops.push(rest.arg.args[1]);
            rest = rest.arg.args[2];
        }
        ops.push(rest);
        return ops;
    }

    substOperands() {
        const {args} = this;
        if (args.length !== 2) return null;
        const [func, paren] = args;
        if (!(func instanceof L.LeanToken) || func.text !== 'Subst') return null;
        if (!(paren instanceof L.LeanParenthesis)) return null;
        const inner = paren.arg;
        if (!(inner instanceof L.LeanCond)) return null;
        const bindings = [];
        const split = (n) => {
            if (n instanceof L.LeanEq && n.lhs instanceof L.LeanToken) return {name: n.lhs, value: n.rhs};
            if (n instanceof L.LeanBinaryBoolean && !(n instanceof L.LeanLogic)) {
                const inner = split(n.lhs);
                if (!inner) return null;
                const value = n.clone();
                value.args = [inner.value, n.rhs];
                return {name: inner.name, value};
            }
            return null;
        };
        const collect = (n) => {
            if (n instanceof L.Lean_land) return collect(n.lhs) && collect(n.rhs);
            const binding = split(n);
            if (!binding) return false;
            bindings.push(binding);
            return true;
        };
        if (!collect(inner.rhs)) return null;
        return {body: inner.lhs, bindings};
    }

    is_Tendsto() {
        const args = this.args;
        if (args.length !== 4) return false;
        const func = args[0];
        if (func instanceof L.LeanToken) return func.text === 'Tendsto';
        return (
            func instanceof L.LeanProperty &&
            func.rhs instanceof L.LeanToken && func.rhs.text === 'Tendsto'
        );
    }

    /** `Ico` / `Finset.Ico` / `Set.Ico` (and Icc, Ioc, Ioo, Ici, Iic, Ioi, Iio). */
    intervalCtor() {
        const func = this.args[0];
        if (func instanceof L.LeanToken) return func.text;
        if (func instanceof L.LeanProperty && func.rhs instanceof L.LeanToken) return func.rhs.text;
        return null;
    }

    /**
     * `descFactorial x k` / `x.descFactorial k` / `Nat.descFactorial n k`
     * (same shapes for `ascFactorial`).
     */
    factorialPowerOperands() {
        const {args} = this;
        const func = args[0];
        if (func instanceof L.LeanToken && args.length === 3)
            return [args[1], args[2]];
        if (func instanceof L.LeanProperty && func.rhs instanceof L.LeanToken) {
            if (args.length === 2) return [func.lhs, args[1]];
            if (args.length === 3) return [args[1], args[2]];
        }
        return null;
    }

    /** Falling \(x^{\underline{k}}\) / rising \(x^{\overline{k}}\). */
    factorialPowerLatexFormat() {
        if (!this.factorialPowerOperands()) return null;
        const func = this.args[0];
        const name = func instanceof L.LeanToken ? func.text
            : func instanceof L.LeanProperty && func.rhs instanceof L.LeanToken ? func.rhs.text
            : null;
        switch (name) {
            case 'descFactorial':
                return '{%s}^{\\underline{%s}}';
            case 'ascFactorial':
                return '{%s}^{\\overline{%s}}';
            default:
                return null;
        }
    }

    /** `Ico a b` → `[a, b)`. */
    intervalLatexFormat() {
        const ctor = this.intervalCtor();
        if (!ctor) return null;
        switch (this.args.length) {
            case 2:
                switch (ctor) {
                    case 'Ici':
                        return '\\left[%s, \\infty\\right)';
                    case 'Iic':
                        return '\\left(-\\infty, %s\\right]';
                    case 'Ioi':
                        return '\\left(%s, \\infty\\right)';
                    case 'Iio':
                        return '\\left(-\\infty, %s\\right)';
                    default:
                        return null;
                }
            case 3:
                switch (ctor) {
                    case 'Ioc':
                        return '\\left(%s, %s\\right]';
                    case 'Ioo':
                        return '\\left(%s, %s\\right)';
                    case 'Icc':
                        return '\\left[%s, %s\\right]';
                    case 'Ico':
                        return '\\left[%s, %s\\right)';
                    default:
                        return null;
                }
            default:
                return null;
        }
    }

    is_Sum() {
        const [func, zero] = this.args;
        return func instanceof L.LeanProperty && 
            func.lhs instanceof L.LeanParenthesis && func.lhs.arg instanceof L.LeanStack &&
            func.rhs instanceof L.LeanToken && func.rhs.text === 'sum' && 
            zero instanceof L.LeanToken && 
            zero.text === '0';
    }

    is_Prod() {
        const [func, zero] = this.args;
        return func instanceof L.LeanProperty &&
            func.lhs instanceof L.LeanParenthesis && func.lhs.arg instanceof L.LeanStack &&
            func.rhs instanceof L.LeanToken && func.rhs.text === 'prod' &&
            zero instanceof L.LeanToken &&
            zero.text === '0';
    }

    is_MatProd() {
        const {args} = this;
        if (args.length !== 3) return false;
        const func = args[0];
        const isMatProd =
            (func instanceof L.LeanToken && func.text === 'matProd') ||
            (func instanceof L.LeanProperty &&
                func.rhs instanceof L.LeanToken &&
                func.rhs.text === 'matProd');
        if (!isMatProd) return false;
        const peel = (arg) => (arg instanceof L.LeanParenthesis ? arg.arg : arg);
        const fn = peel(args[2]);
        if (!(fn instanceof L.LeanFun)) return false;
        const arrow = fn.arg;
        return arrow instanceof L.LeanRightarrow || arrow instanceof L.Lean_mapsto;
    }

    /**
     * LaTeX parts for matProd: `[i, n, body]` for `\prod\limits_{i < n} {body}`.
     * @returns {[string, string, string] | null}
     */
    matProdLatexParts(syntax) {
        if (!this.is_MatProd()) return null;
        const peel = (arg) => (arg instanceof L.LeanParenthesis ? arg.arg : arg);
        const n = peel(this.args[1]);
        const arrow = peel(this.args[2]).arg;
        let binder = peel(arrow.lhs);
        if (binder instanceof L.LeanColon) binder = binder.lhs;
        return [binder.toLatex(syntax), n.toLatex(syntax), arrow.rhs.toLatex(syntax)];
    }

    /** An explicit named-implicit argument `(name := value)`, as in `eye (α := α) m`. */
    isNamedImplicitArg(arg) {
        const a = arg instanceof L.LeanParenthesis ? arg.arg : arg;
        return a instanceof L.LeanAssign && a.lhs instanceof L.LeanToken;
    }

    /**
     * True when this application supplies at least one `(name := value)` argument.
     * Usually the head is index 0; after a source newline split, a continued
     * application can start with the named argument itself.
     */
    hasNamedImplicitArgs() {
        return this.args.some((arg) => this.isNamedImplicitArg(arg));
    }

    /**
     * Application args for LaTeX: explicit named arguments such as
     * `(α := Fin d)` are implementation details and do not render. A non-named
     * head stays at index 0 so specialized arity checks keep working.
     */
    latexPositionalArgs() {
        if (!this.hasNamedImplicitArgs()) return this.args;
        if (this.isNamedImplicitArg(this.args[0]))
            return this.args.filter((arg) => !this.isNamedImplicitArg(arg));
        return [this.args[0], ...this.args.slice(1).filter((arg) => !this.isNamedImplicitArg(arg))];
    }

    /**
     * The single positional argument of `eye n` / `Tensor.eye n`, ignoring explicit
     * named-implicit args such as `(α := α)`; null for any other function or arity.
     */
    eyePositionalArgs(args) {
        const func = args[0];
        const isEye =
            (func instanceof L.LeanToken && func.text === 'eye') ||
            (func instanceof L.LeanProperty &&
                func.rhs instanceof L.LeanToken &&
                func.rhs.text === 'eye');
        if (!isEye) return null;
        const positional = args.slice(1).filter((arg) => !this.isNamedImplicitArg(arg));
        return positional.length === 1 ? positional : null;
    }

    is_indented() {
        const parent = this.parent;
        return (
            parent instanceof L.LeanStatements ||
            L.LeanArgsCommaSeparated.startsNewLine(this) ||
            parent instanceof LeanArgsNewLineSeparated ||
            L.LeanIte.branchIndented(this)
        );
    }

    isProp(vars) {
        const targs = this.args.map((a) => this.get_type(vars, a));
        const type0 = targs[0];
        if (type0 != null && typeof type0 === 'object') {
            const rest = targs.slice(1).map((x) => String(x ?? ''));
            if (leanVarsGetitem(type0, rest) === 'Prop') return true;
        }
        const {args} = this;
        const func = args[0];
        if (func instanceof L.LeanToken) {
            switch (func.text) {
                case 'HEq':
                case 'Infinitesimal':
                case 'Infinite':
                case 'InfinitePos':
                case 'InfiniteNeg':
                case 'Tendsto':
                    return true;
                default:
            }
        } else if (
            func instanceof L.LeanProperty &&
            func.rhs instanceof L.LeanToken &&
            func.rhs.text === 'Tendsto'
        ) {
            return true;
        }
        if (args.length == 3 && args[1] instanceof L.LeanToken && args[1].text === 'is')
            return true;
    }

    is_space_separated() {
        return true;
    }

    /**
     * @param {Record<string, unknown> | null} [syntax]
     * @returns {string[]}
     */
    /**
     * Identity sugar for LaTeX:
     * - `id (α := T) e` / `id (α := T) e x …` → `e` / `e x …`
     * - `@id (T) e` / `@id (T) e x …` → `e` / `e x …`
     * Returns the operand nodes to render, or null.
     */
    idLatexOperands() {
        const {args} = this;
        if (args.length < 3 || !(args[0] instanceof L.LeanToken))
            return null;
        const head = args[0].text;
        if (head === 'id') {
            const named = args[1] instanceof L.LeanParenthesis ? args[1].arg : args[1];
            if (!(named instanceof L.LeanAssign && named.lhs instanceof L.LeanToken && named.lhs.text === 'α'))
                return null;
        } else if (head === '@id') {
            // `@id (T) e …` — typed positional; not a named `(α := …)`
            if (!(args[1] instanceof L.LeanParenthesis) || args[1].arg instanceof L.LeanAssign)
                return null;
        } else {
            return null;
        }
        const rest = args.slice(2);
        if (rest.length === 1) {
            let inner = rest[0];
            if (
                inner instanceof L.LeanParenthesis &&
                !(inner.arg instanceof L.LeanColon) &&
                this.canStripIdParen(inner.arg)
            )
                inner = inner.arg;
            return [inner];
        }
        return rest;
    }

    /** Single-operand identity (`id` / `@id`); null when trailing apps remain. */
    idLatexInner() {
        const ops = this.idLatexOperands();
        return ops && ops.length === 1 ? ops[0] : null;
    }

    /**
     * `A op B op' C` compares `op.stack_priority` with `op'.input_priority`.
     * After dropping `id`, `inner` is `op` on the left and `op'` on the right.
     */
    canStripIdParen(inner) {
        const parent = this.parent;
        if (!parent) return true;
        if (parent instanceof L.LeanBinary) {
            if (parent.lhs === this)
                return parent.constructor.input_priority <= inner.stack_priority;
            if (parent.rhs === this)
                return inner.constructor.input_priority > parent.stack_priority;
        }
        return inner.constructor.input_priority > parent.stack_priority;
    }

    static isProbBinderHead(node) {
        if (node instanceof L.LeanProb) return true;
        return (
            node instanceof L.LeanGet &&
            node.args[0] instanceof L.LeanToken &&
            node.args[0].text === 'ℙ'
        );
    }

    /** A numeric event is not an observation, so it is not a random argument (magenta).
     * The random variable itself (`x` of `x[i]`) stays red. */
    static clearRandomArguments(n) {
        const walk = (x) => {
            if (!x || typeof x !== 'object') return;
            if (x instanceof L.LeanToken) {
                delete x.kwargs.isRandomArgument;
                return;
            }
            if (Array.isArray(x.args)) for (const a of x.args) walk(a);
        };
        walk(n);
    }

    static markProbBinderArgs(node) {
        const peel = (n) => {
            while (n instanceof L.LeanProperty) n = n.args[0]; // `ℙ[…](…).toReal`
            while (n instanceof L.LeanParenthesis || n instanceof L.LeanBrace)
                n = n instanceof L.LeanParenthesis ? n.arg : n.args[0];
            return n;
        };
        const markRV = (n) => {
            // head only (`Lean.headTokens`): `a t` / `s (t + 1)` → `a`/`s` red, index black
            for (const h of Lean.headTokens(n)) {
                delete h.kwargs.isRandomArgument;
                h.kwargs.isRandomVariable = true;
            }
        };
        const markFactor = (n) => {
            if (!n) return;
            n = peel(n);
            // An observation `x = «\sf{x}»` (and a conjunction of them). A numeric
            // event `{|…| < ε}` is not one: do not paint it magenta. `x` stays red.
            if (n instanceof L.LeanEq) {
                markRV(peel(n.lhs));
                return;
            }
            if (n instanceof L.LeanCond) {
                markFactor(n.lhs);
                // `s = «\sf{s}»` elides to `s`, and that conditioner is the random
                // variable (red), not a random argument.
                markFactor(n.rhs);
                return;
            }
            if (n instanceof LeanArgsCommaSeparated) {
                for (const a of n.args) markFactor(a);
                return;
            }
            if (typeof L.Lean_land !== 'undefined' && n instanceof L.Lean_land) {
                markFactor(n.lhs);
                markFactor(n.rhs);
                return;
            }
            // RA form `ℙ[π](x)` / `ℙ[π](x, y)` (Part7 probRA): magenta heads.
            // Numeric events stay non-magenta via clearRandomArguments.
            const isRATerm = (x) => {
                x = peel(x);
                if (x instanceof L.LeanToken) return true;
                if (x instanceof L.LeanGet) return isRATerm(x.args[0]);
                if (x instanceof LeanArgsSpaceSeparated && x.args[0] instanceof L.LeanToken)
                    return true;
                if (x instanceof LeanArgsCommaSeparated)
                    return x.args.length > 0 && x.args.every(isRATerm);
                return false;
            };
            if (isRATerm(n)) {
                for (const h of Lean.headTokens(n)) {
                    delete h.kwargs.isRandomVariable;
                    h.kwargs.isRandomArgument = true;
                }
                return;
            }
            LeanArgsSpaceSeparated.clearRandomArguments(n);
        };
        markFactor(node);
    }

    static bvarQuotationName(n) {
        const peel = (x) => (x instanceof L.LeanParenthesis ? x.arg : x);
        n = peel(n);
        if (!(n instanceof L.LeanDoubleAngleQuotation)) return null;
        const lhs = n.boundValueLhs();
        return lhs instanceof L.LeanToken ? lhs : null;
    }

    static rvEqToken(n) {
        const peel = (x) => {
            while (x instanceof L.LeanParenthesis) x = x.arg; // `(a t)` / `(«\sf{a}» t)`
            return x;
        };
        n = peel(n);
        if (!(n instanceof L.LeanEq)) return null;
        const lhs = peel(n.lhs);
        // `x`, a slice `x[:t + 1]`, or an indexed variable `x 0`
        if (
            !(
                lhs instanceof L.LeanToken ||
                (lhs instanceof L.LeanGet && lhs.args[0] instanceof L.LeanToken) ||
                (lhs instanceof LeanArgsSpaceSeparated && lhs.args[0] instanceof L.LeanToken)
            )
        )
            return null;
        // rhs spells the same expression with its base wrapped as `«\sf{x}»` / `«\sf{x}»[t]`
        const rhsText = strStmt(peel(n.rhs)).trim(); // peel so `(«\sf{a}» t)` matches `a t`
        if (!/«\\sf\{[A-Za-z]\}»/.test(rhsText)) return null;
        const plain = rhsText.replace(/«\\sf\{([A-Za-z])\}»/g, '$1');
        if (plain !== strStmt(lhs).trim()) return null;
        return lhs;
    }

    static collectProbEventRVs(n) {
        const peel = (x) => (x instanceof L.LeanParenthesis ? x.arg : x);
        const out = [];
        const walk = (node) => {
            node = peel(node);
            if (typeof L.Lean_land !== 'undefined' && node instanceof L.Lean_land) {
                return walk(node.lhs) && walk(node.rhs);
            }
            const tok = LeanArgsSpaceSeparated.rvEqToken(node);
            if (!tok) return false;
            out.push(tok);
            return true;
        };
        if (!walk(n) || out.length === 0) return null;
        return out;
    }

    markProbBinderColors() {
        const {args} = this;
        // `ℙ[π](event)`, promoted LeanProb, `….toReal`, mid-juxtaposition
        for (let i = 0; i < args.length; i++) {
            let n = args[i];
            while (n instanceof L.LeanProperty) n = n.args[0];
            if (n instanceof L.LeanProb) {
                LeanArgsSpaceSeparated.markProbBinderArgs(n.scope);
                continue;
            }
            if (i + 1 >= args.length) continue;
            if (!LeanArgsSpaceSeparated.isProbBinderHead(args[i])) continue;
            LeanArgsSpaceSeparated.markProbBinderArgs(args[i + 1]);
        }
    }

    static isExpectBinderHead(node) {
        if (node instanceof L.LeanExpect) return true;
        return (
            node instanceof L.LeanGet &&
            node.args[0] instanceof L.LeanToken &&
            node.args[0].text === '𝔼'
        );
    }

    /**
     * Collect bound names (`x`) and free RA names (`y`) from the 𝔼 binder: `x: 𝕡 | y`
     * (`Expectation.partialRV` / `partialRV_cond`), `x: 𝕡`, or `r, s : T`.
     */
    static expectBinderNames(index) {
        const bound = new Set();
        const free = new Set();
        const peel = (n) => (n instanceof L.LeanParenthesis ? n.arg : n);
        const addTok = (n, into) => {
            n = peel(n);
            if (n instanceof L.LeanToken) into.add(n.text);
            else if (n instanceof L.LeanColon) addTok(n.lhs, into);
            else if (n instanceof LeanArgsCommaSeparated)
                for (const a of n.args) addTok(a, into);
        };
        const ix = peel(index);
        if (ix instanceof L.LeanColon) {
            addTok(ix.lhs, bound);
            let ty = peel(ix.rhs);
            if (ty instanceof L.LeanCond) {
                addTok(ty.rhs, free);
            }
        } else if (ix instanceof L.LeanCond) {
            // rare: bare `x | y` without colon
            addTok(ix.lhs, bound);
            addTok(ix.rhs, free);
        } else if (ix instanceof LeanArgsCommaSeparated) {
            // `r, s : T` parses as `[r, (s : T)]`
            for (const a of ix.args) addTok(a, bound);
        }
        return {bound, free};
    }

    /** Whether an `=` (`LeanEq`) occurs anywhere in `n` (observation-style 𝔼 condition). */
    static containsEq(n) {
        if (!n || typeof n !== 'object') return false;
        if (n instanceof L.LeanEq) return true;
        return Array.isArray(n.args) && n.args.some((a) => LeanArgsSpaceSeparated.containsEq(a));
    }

    /**
     * σ-algebra conditioning `𝔼[xs: π](body | t₁, t₂, …)` (no `=`): every conditioner term is a
     * random argument, magenta on its head only (`Lean.headTokens`: `s t` → `s`, `t` stays black).
     */
    static markConditionerTerm(x) {
        for (const h of Lean.headTokens(x)) h.kwargs.isRandomArgument = true;
    }

    /**
     * `Measurable (r t, s t, a t)`: a tuple (2+ components) of random variables is a joint random
     * variable, so each component's head is red. Only a parenthesized tuple directly under
     * `Measurable`: a single argument (`Measurable f`) is usually an ordinary function.
     */
    markMeasurableTupleColors() {
        const {args} = this;
        const {LeanToken, LeanParenthesis} = L;
        if (args.length !== 2 || !(args[0] instanceof LeanToken) || args[0].text !== 'Measurable') return;
        const tuple = args[1] instanceof LeanParenthesis ? args[1].arg : null;
        if (!(tuple instanceof LeanArgsCommaSeparated) || tuple.args.length < 2) return;
        for (const h of Lean.headTokens(tuple)) h.kwargs.isRandomVariable = true;
    }

    /** Walk body; mark free names magenta, bound names red (bound wins if overlap). */
    static markExpectBodyColors(body, bound, free) {
        const peelTop = (x) => (x instanceof L.LeanParenthesis ? x.arg : x);
        // `(body | t₁, t₂, …)` parses as `[(body | t₁), t₂, …]` (`,` binds looser than `|`).
        const top = peelTop(body);
        if (top instanceof LeanArgsCommaSeparated && top.args[0] instanceof L.LeanCond) {
            const terms = [top.args[0].rhs, ...top.args.slice(1)];
            if (!terms.some((t) => LeanArgsSpaceSeparated.containsEq(t))) {
                LeanArgsSpaceSeparated.markExpectBodyColors(top.args[0].lhs, bound, free);
                for (const t of terms) LeanArgsSpaceSeparated.markConditionerTerm(t);
                return;
            }
        }
        const walk = (n) => {
            if (!n || typeof n !== 'object') return;
            if (n instanceof L.LeanToken) {
                if (bound.has(n.text)) n.kwargs.isRandomVariable = true;
                else if (free.has(n.text)) n.kwargs.isRandomArgument = true;
                return;
            }
            // Body `(expr | y)`: the RHS of BitOr is the condition (observations or conditioner terms).
            if (n instanceof L.LeanCond) {
                walk(n.lhs);
                const peel = (x) => (x instanceof L.LeanParenthesis ? x.arg : x);
                let rhs = peel(n.rhs);
                const condRVs = LeanArgsSpaceSeparated.collectProbEventRVs(rhs);
                if (condRVs) {
                    for (const t of condRVs) {
                        // `s`, a slice `s[:t + 1]`, or an indexed variable `s t`: colour the sequence name
                        const head = t instanceof L.LeanToken ? t
                            : (t instanceof L.LeanGet || t instanceof LeanArgsSpaceSeparated) ? t.args[0] : null;
                        if (head instanceof L.LeanToken) head.kwargs.isRandomVariable = true;
                    }
                    return;
                }
                // Observation conditions (`| y = y0`, `| y = y0 ∧ z = z0`) keep their colouring.
                if (LeanArgsSpaceSeparated.containsEq(rhs)) {
                    const markFreeList = (x) => {
                        x = peel(x);
                        if (x instanceof L.LeanToken) {
                            if (!bound.has(x.text)) x.kwargs.isRandomArgument = true;
                            return;
                        }
                        if (x instanceof LeanArgsCommaSeparated)
                            for (const a of x.args) markFreeList(a);
                    };
                    markFreeList(rhs);
                    return;
                }
                LeanArgsSpaceSeparated.markConditionerTerm(rhs);
                return;
            }
            if (Array.isArray(n.args)) for (const a of n.args) walk(a);
        };
        walk(body);
    }

    markExpectBinderColors() {
        const {args} = this;
        for (let i = 0; i < args.length; i++) {
            let n = args[i];
            while (n instanceof L.LeanProperty) n = n.args[0];
            if (n instanceof L.LeanExpect) {
                LeanArgsSpaceSeparated.markOneExpectBinder(n, n.scope);
                continue;
            }
            if (i + 1 >= args.length) continue;
            if (!LeanArgsSpaceSeparated.isExpectBinderHead(args[i])) continue;
            LeanArgsSpaceSeparated.markOneExpectBinder(args[i], args[i + 1]);
        }
    }

    /** Colour one `𝔼[head](body)` / `𝕍𝕒𝕣[head](body)` (body may be `….toReal`). */
    static markOneExpectBinder(head, body) {
        const index = head instanceof L.LeanExpect || head instanceof L.LeanVar ? head.bound : head.rhs;
        const {bound, free} = LeanArgsSpaceSeparated.expectBinderNames(index);
        // Free RA names from the body's `| y`.
        const peel = (n) => (n instanceof L.LeanParenthesis ? n.arg : n);
        while (body instanceof L.LeanProperty) body = body.args[0]; // `𝔼[…](…).toReal`
        const b = peel(body);
        if (b instanceof L.LeanCond) {
            const addTok = (n) => {
                n = peel(n);
                if (n instanceof L.LeanToken) free.add(n.text);
                else if (n instanceof LeanArgsCommaSeparated)
                    for (const a of n.args) addTok(a);
            };
            addTok(b.rhs);
        }
        LeanArgsSpaceSeparated.markExpectBodyColors(body, bound, free);
        // Bound names under 𝔼 / 𝕍𝕒𝕣 (`r` / `s` in `r, s : T`, or `x` in `x: 𝕡`) should be red too.
        const markBinderRed = (n) => {
            n = peel(n);
            if (n instanceof L.LeanToken && bound.has(n.text))
                n.kwargs.isRandomVariable = true;
            else if (n instanceof L.LeanGet) {
                // An indexed binder colors only its base; do not add it to the body scope,
                // where a local `let` / `fun` binder with the same name may shadow it.
                const base = peel(n.lhs);
                if (base instanceof L.LeanToken) base.kwargs.isRandomVariable = true;
            }
            else if (n instanceof L.LeanColon) markBinderRed(n.lhs);
            else if (n instanceof LeanArgsCommaSeparated)
                for (const a of n.args) markBinderRed(a);
        };
        markBinderRed(index);
    }

    // Keep Real.exp as a qualified application alongside Real.sin and Real.cos.
    isQualifiedExpPower() {
        const [func] = this.args;
        return this.args.length === 2 && func instanceof L.LeanProperty && func.fieldName === 'exp' &&
            !(func.lhs instanceof L.LeanToken && func.lhs.text === 'Real');
    }

    isBinomialChoose() {
        const [func] = this.args;
        if (!(func instanceof L.LeanProperty) || func.fieldName !== 'choose') return false;
        // Nat.choose n k and n.choose k are binomials. Classical.choose h is a function call.
        if (L.LeanProperty.isNamespace(func.lhs))
            return func.lhs.text === 'Nat' && this.args.length === 3;
        return this.args.length === 2;
    }

    latexArgs(syntax = null) {
        this.markProbBinderColors();
        this.markExpectBinderColors();
        this.markMeasurableTupleColors();
        if (this.args.length === 2 && this.args[0] instanceof L.LeanProperty &&
            this.args[0].fieldName === 'gcd' && !L.LeanProperty.isNamespace(this.args[0].lhs))
            return [this.args[0].lhs.toLatex(syntax), this.args[1].toLatex(syntax)];
        // `A.softmax 0`: the axis is folded into the function name, so the args swap.
        {
            const [func, axis] = this.args;
            if (
                this.args.length === 2 &&
                func instanceof L.LeanProperty &&
                func.rhs instanceof L.LeanToken && func.rhs.text === 'softmax' &&
                axis instanceof L.LeanToken && /^\d+$/u.test(axis.text || '') &&
                !L.LeanProperty.isNamespace(func.lhs)
            ) {
                if (syntax) syntax.softmax = true;
                return [axis.toLatex(syntax), func.lhs.toLatex(syntax)];
            }
        }
        const matrixArgs = this.matrixLatexArgs(syntax);
        if (matrixArgs) return matrixArgs;
        const idOps = this.idLatexOperands();
        if (idOps) {
            return idOps.map((arg) => {
                if (arg instanceof L.LeanParenthesis && arg.arg instanceof L.LeanDiv)
                    arg = arg.arg;
                return arg.toLatex(syntax);
            });
        }

        const joint = this.jointRandomSymbolOperands();
        if (joint) return joint.map((a) => L.LeanParenthesis.peelLatex(a).toLatex(syntax));
        const subst = this.substOperands();
        if (subst)
            return [
                subst.body.toLatex(syntax),
                // a compound value is parenthesized in Lean (`term:max`); the subscript needs no parentheses
                ...subst.bindings.flatMap(({name, value}) => [
                    name.toLatex(syntax),
                    L.LeanParenthesis.peelLatex(value).toLatex(syntax),
                ]),
            ];
        const {args} = this;
        const func = args[0];
        if (this.is_MatProd()) return this.matProdLatexParts(syntax);
        if (this.eyePositionalArgs(args)) {
            if (syntax) syntax.eye = true;
            return [];
        }
        if (this.is_Abs()) {
            const stripped = this.strip_parenthesis();
            return [stripped[1].toLatex(syntax)];
        }
        if (this.is_Tendsto()) {
            return [args[2].toLatex(syntax), args[1].toLatex(syntax), args[3].toLatex(syntax)];
        }
        const innerArgs = this.innerOperands();
        if (innerArgs) {
            const peel = (arg) => L.LeanParenthesis.peelLatex(arg);
            return innerArgs.map((a) => peel(a).toLatex(syntax));
        }

        if (this.intervalLatexFormat()) {
            const s = this.strip_parenthesis();
            if (syntax && func instanceof L.LeanToken) syntax[func.text] = true;
            if (args.length === 2) return [s[1].toLatex(syntax)];
            return [s[1].toLatex(syntax), s[2].toLatex(syntax)];
        }
        if (this.factorialPowerLatexFormat()) {
            const [n, k] = this.factorialPowerOperands();
            const peel = (arg) => L.LeanParenthesis.peelLatex(arg);
            return [n.toLatex(syntax), peel(k).toLatex(syntax)];
        }
        if (func instanceof L.LeanToken) {
            const fn = func.text;
            if (syntax) syntax[fn] = true;
            switch (args.length) {
                case 2:
                    switch (fn) {
                        case 'exp':
                        case 'cexp': {
                            const s = this.strip_parenthesis();
                            return [s[1].toLatex(syntax)];
                        }
                        case 'arcsin':
                        case 'arccos':
                        case 'arctan':
                        case 'sin':
                        case 'cos':
                        case 'tan':
                        case 'arg':
                        case 'arcsec':
                        case 'arccsc':
                        case 'arccot':
                        case 'arcsinh':
                        case 'arccosh':
                        case 'arctanh':
                        case 'arccoth': {
                            let arg = args[1];
                            if (arg instanceof L.LeanParenthesis && arg.arg instanceof L.LeanDiv) arg = arg.arg;
                            return [arg.toLatex(syntax)];
                        }
                        case 'Zeros':
                        case 'Ones': {
                            const s = this.strip_parenthesis();
                            return [s[1].toLatex(syntax)];
                        }
                        case 'chiSquare':
                        case 'chiSquaredReal': {
                            // `chiSquare n` / legacy `chiSquaredReal n` — peel grouping parens.
                            // Qualified `Real.chiSquare n` is handled via LeanProperty below.
                            let arg = args[1];
                            if (arg instanceof L.LeanParenthesis && arg.arg instanceof L.LeanDiv)
                                arg = arg.arg;
                            else
                                arg = L.LeanParenthesis.peelLatex(arg);
                            return [arg.toLatex(syntax)];
                        }
                        default:
                    }
                    break;
                case 3:
                    switch (fn) {
                        case 'gaussianReal':
                        case 'multivariateGaussian':
                        case 'fisherReal': {
                            // `gaussianReal μ σ` — peel grouping parens; `\mathcal{N}` is the format atom.
                            const peel = (arg) => {
                                if (arg instanceof L.LeanParenthesis && arg.arg instanceof L.LeanDiv)
                                    arg = arg.arg;
                                else
                                    arg = L.LeanParenthesis.peelLatex(arg);
                                return arg.toLatex(syntax);
                            };
                            return [peel(args[1]), peel(args[2])];
                        }
                        default:
                    }
                    break;
                default:
            }
        } else if (this.is_Sum() || this.is_Prod()) {
            return this.args[0].lhs.arg.latexArgs();
        } else if (this.isBinomialChoose()) {
            const n = args.length === 2 ? func.lhs : args[1];
            const k = args.length === 2 ? args[1] : args[2];
            // `(i : ℕ).choose j` / `Nat.choose (i : ℕ) j` — drop Fin→ℕ (or any simple
            // type) ascriptions so LaTeX is `\binom{i}{j}`, not `\binom{i : ℕ}{j}`.
            const peelChooseArg = (arg) => {
                arg = L.LeanParenthesis.peelLatex(arg);
                if (arg instanceof L.LeanColon && arg.rhs instanceof L.LeanToken)
                    return arg.lhs;
                if (
                    arg instanceof L.LeanParenthesis &&
                    arg.arg instanceof L.LeanColon &&
                    arg.arg.rhs instanceof L.LeanToken
                )
                    return arg.arg.lhs;
                return arg;
            };
            return [peelChooseArg(n).toLatex(syntax), peelChooseArg(k).toLatex(syntax)];
        }
        if (this.isQualifiedExpPower()) {
            // Match bare `exp x`: the exponent slot is already braced, so source
            // grouping parentheses add nothing — `Exp.exp (a / b)` → `e ^ {a / b}`,
            // `Exp.exp (a *ᵥ b)` → `e ^ {a *ᵥ b}`. A tuple or `·` section keeps
            // its pair (`strip_parenthesis`).
            return [this.strip_parenthesis()[1].toLatex(syntax)];
        }
        if (
            func instanceof L.LeanProperty &&
            func.rhs instanceof L.LeanToken &&
            (func.rhs.text === 'card' || func.rhs.text === 'det') &&
            args.length === 2
        ) {
            let arg = args[1];
            if (arg instanceof L.LeanParenthesis && !(arg.arg instanceof L.LeanColon))
                arg = arg.arg;
            return [arg.toLatex(syntax)];
        }
        if (
            func instanceof L.LeanProperty &&
            func.lhs instanceof L.LeanToken &&
            func.lhs.text === 'Real' &&
            func.rhs instanceof L.LeanToken &&
            func.rhs.text === 'chiSquare' &&
            args.length === 2
        ) {
            // `Real.chiSquare n` — same peel as bare `chiSquare n`.
            let arg = args[1];
            if (arg instanceof L.LeanParenthesis && arg.arg instanceof L.LeanDiv)
                arg = arg.arg;
            else
                arg = L.LeanParenthesis.peelLatex(arg);
            return [arg.toLatex(syntax)];
        }
        if (
            func instanceof L.LeanProperty &&
            func.lhs instanceof L.LeanToken &&
            func.rhs instanceof L.LeanToken &&
            args.length === 2 &&
            (
                func.lhs.text === 'Real' ||
                func.lhs.text === 'Complex' ||
                func.lhs.text === 'Hyperreal' ||
                func.lhs.text === 'Sin' ||
                func.lhs.text === 'Cos' ||
                func.lhs.text === 'Tan' ||
                func.lhs.text === 'Cot' ||
                func.lhs.text === 'Log' ||
                func.lhs.text === 'Arctan'
            ) &&
            func.rhs.text === 'log'
        ) {
            // `Real.log x` — drop namespace and group the argument.
            // Trig namespace calls such as `Real.tan` / `Real.arctan` stay dotted.
            let arg = args[1];
            if (arg instanceof L.LeanParenthesis && arg.isLatexArgAscription())
                arg = L.LeanParenthesis.peelNestedTermAscription(arg.latexContentArg().lhs);
            else
                arg = L.LeanParenthesis.peelLatex(arg);
            return [arg.toLatex(syntax)];
        }
        return this.latexPositionalArgs().map((arg) => {
            // Keep Expect/Prob binder parens around a Div body; only peel redundant (div).
            if (
                arg instanceof L.LeanParenthesis &&
                arg.arg instanceof L.LeanDiv &&
                !arg.latexParenRequired()
            )
                arg = arg.arg;
            return arg.toLatex(syntax)
        });
    }

    latexFormat() {
        const rows = this.matrixLatexSpec();
        if (rows) return L.LeanAppend.bmatrixFormat(rows.length, rows[0].length);
        const idOpsFmt = this.idLatexOperands();
        if (idOpsFmt) {
            if (idOpsFmt.length === 1) return '%s';
            return Array(idOpsFmt.length).fill('{%s}').join('\\ ');
        }

        const joint = this.jointRandomSymbolOperands();
        if (joint) return `\\left(${joint.map(() => '{%s}').join(', ')}\\right)`; // a tuple keeps its parentheses
        const subst = this.substOperands();
        if (subst) {
            // Subs print: `\left. expr \right|_{\substack{x=x_0 \\ y=y_0}}`
            const subs = subst.bindings.map(() => '{%s} = {%s}').join(' \\\\ ');
            if (subst.bindings.length === 1) return `\\left. {%s} \\right|_{${subs}}`;
            return `\\left. {%s} \\right|_{\\substack{${subs}}}`;
        }
        const {args} = this;
        const func = args[0];
        if (this.is_Abs()) return '\\left|{%s}\\right|';
        if (this.is_Tendsto()) return '{%s} \\xrightarrow{\\,%s\\,} {%s}';
        if (this.innerOperands()) return '\\left\\langle {%s}, {%s} \\right\\rangle';

        if (this.is_MatProd()) return '\\prod\\limits_{%s < %s} {%s}';
        if (this.eyePositionalArgs(args)) return '\\mathbb{I}';
        const interval = this.intervalLatexFormat();
        if (interval) return interval;
        const factorialPower = this.factorialPowerLatexFormat();
        if (factorialPower) return factorialPower;
        if (func instanceof L.LeanToken) {
            switch (args.length) {
                case 2:
                    switch (func.text) {
                        case 'exp':
                        case 'cexp':
                            return '{\\color{RoyalBlue} e} ^ {%s}';
                        case 'arcsin':
                        case 'arccos':
                        case 'sin':
                        case 'cos':
                        case 'tan':
                        case 'arg':
                            return `\\${func.text} {%s}`;
                        case 'arctan':
                            // Prefer `\tan^{-1}` over `\arctan`. Namespace `Real.arctan` stays dotted.
                            return '\\tan^{-1} {%s}';
                        case 'arcsec':
                        case 'arccsc':
                        case 'arccot':
                        case 'arcsinh':
                        case 'arccosh':
                        case 'arctanh':
                        case 'arccoth':
                            return `${func.text}\\ {%s}`;
                        case 'Zeros':
                            return '\\mathbf{0}_{%s}';
                        case 'Ones':
                            return '\\mathbf{1}_{%s}';
                        case 'chiSquare':
                        case 'chiSquaredReal':
                            // LaTeX: `\mathcal{X}^{2}%s` with `%s` = `\left(n\right)` (one atom; no space before the paren).
                            return '\\mathcal{X}^{2}\\left(%s\\right)';
                        default:
                    }
                    break;
                case 3:
                    switch (func.text) {
                        case 'gaussianReal':
                        case 'multivariateGaussian':
                            // LaTeX: `\mathcal{N}%s` with `%s` = `\left(μ, σ\right)` (one atom; no space before the paren).
                            return '\\mathcal{N}\\left(%s, %s\\right)';
                        case 'fisherReal':
                            // Fisher-Snedecor F(d1, d2): upright F, same juxta peel as gaussianReal.
                            return '\\mathrm{F}\\left(%s, %s\\right)';
                        default:
                    }
                    break;
                default:
            }
        } else if (this.is_Sum() || this.is_Prod()) {
            return `\\${this.args[0].rhs.text}\\limits_{\\substack{%s}} {%s}`;
        } else if (func instanceof L.LeanProperty && func.rhs instanceof L.LeanToken) {
            if (this.isQualifiedExpPower())
                return '{\\color{RoyalBlue} e} ^ {%s}';
            if (func.rhs.text === 'fmod' && args.length === 2) return '{%s}{%s}';
            if (func.rhs.text === 'gcd' && args.length === 2 && !L.LeanProperty.isNamespace(func.lhs))
                return '\\gcd {%s}\\ {%s}';
            if (this.isBinomialChoose())
                return '\\binom{%s}{%s}';
            // `Finset.card {…}` / `Matrix.det M` — bars around the arg, not the namespace.
            if ((func.rhs.text === 'card' || func.rhs.text === 'det') && args.length === 2)
                return '\\left|{%s}\\right|';
            // `A.softmax 0` → `softmax_0 (A)`; `Matrix.softmax A` is a namespace call, not an axis.
            if (
                func.rhs.text === 'softmax' && args.length === 2 &&
                args[1] instanceof L.LeanToken && /^\d+$/u.test(args[1].text || '') &&
                !L.LeanProperty.isNamespace(func.lhs)
            )
                return '\\operatorname{softmax}_{%s}\\left({%s}\\right)';
            // `Real.chiSquare n` -> glued mathcal X^2 (Def Part2).
            if (
                func.rhs.text === 'chiSquare' &&
                func.lhs instanceof L.LeanToken &&
                func.lhs.text === 'Real' &&
                args.length === 2
            )
                return '\\mathcal{X}^{2}\\left(%s\\right)';
            // `Real.log x` → `\log` (drop namespace).
            // Trig namespace calls such as `Real.tan` / `Real.arctan` keep the qualifier.
            if (
                args.length === 2 &&
                func.lhs instanceof L.LeanToken &&
                (
                    func.lhs.text === 'Real' ||
                    func.lhs.text === 'Complex' ||
                    func.lhs.text === 'Hyperreal' ||
                    func.lhs.text === 'Sin' ||
                    func.lhs.text === 'Cos' ||
                    func.lhs.text === 'Tan' ||
                    func.lhs.text === 'Cot' ||
                    func.lhs.text === 'Log' ||
                    func.lhs.text === 'Arctan'
                ) &&
                func.rhs.text === 'log'
            )
                return '\\log\\left({%s}\\right)';
        }
        const n = this.latexPositionalArgs().length;
        return Array(n)
            .fill('{%s}')
            .join('\\ ');
    }

    operand_count() {
        return this.args[0].operand_count();
    }

    strArgs() {
        const args = this.args;
        let start = 0;
        while (start < args.length && args[start] instanceof L.LeanCaret) start++;
        const slice = args.slice(start);
        const p = this.parent;
        if (p instanceof L.LeanTactic && slice.length > 1) {
            const floor = (p.indent ?? 0) + 2;
            return slice.map((a, i) => {
                if (i === 0 || a instanceof L.LeanToken || a instanceof L.LeanCaret) return a;
                if (a instanceof L.LeanTacticSyntax || (typeof a.is_comment === 'function' && a.is_comment())) {
                    const c = a.clone();
                    if ((c.indent ?? 0) < floor) c.indent = floor;
                    return c;
                }
                return a;
            });
        }
        return slice;
    }

    strFormat() {
        const args = this.args;
        const n = args.length;
        if (n === 0) return '';
        let start = 0;
        while (start < n && args[start] instanceof L.LeanCaret) start++;
        if (start >= n) return '';
        if (this.parent instanceof L.LeanTactic) {
            let out = '%s';
            const baseInd = this.indent ?? 0;
            for (let j = start + 1; j < n; j++) {
                const a = args[j];
                // `have` / `let` / `show` extend `LeanTacticSyntax` but not `LeanTactic`; keep them on new lines like `by_contra`.
                // Hanging args (deeper indent than the tactic app) keep source newlines + column.
                let sep;
                const prev = args[j - 1];
                // `refine f _, 0,\n    fun …` — the comma list is indented for its
                // continuation, but its first item shares the tactic's line.
                const sameLine =
                    typeof a.line === 'number' &&
                    typeof prev?.line === 'number' &&
                    a.line === prev.line;
                if (a instanceof L.LeanTacticSyntax || a.is_comment())
                    sep = '\n';
                else if ((a.indent ?? 0) > baseInd && !sameLine)
                    sep = '\n' + ' '.repeat(a.indent);
                else
                    sep = a.tightLeft ? '' : ' ';
                out += sep;
                out += '%s';
            }
            return out;
        }
        let out = '%s';
        for (let j = start + 1; j < n; j++) {
            const a = args[j];
            const prevEnd = Lean.lastSourceLine(args[j - 1]);
            // `f a\n  (b)` — the next argument starts after the previous one ends.
            if (
                a &&
                !(a instanceof L.LeanCaret) &&
                typeof a.line === 'number' &&
                prevEnd >= 0 &&
                a.line > prevEnd
            ) {
                const own = typeof a.stringIndent === 'function' ? a.stringIndent() : 0;
                out += '\n' + (own > 0 ? '' : ' '.repeat(Math.max(0, a.indent ?? 0)));
            } else if (!a?.tightLeft) {
                out += ' ';
            }
            out += '%s';
        }
        return out;
    }

    tactic_block_info() {
        if (!this.cache) this.cache = {};
        if (this.cache.tactic_block_info != null)
            return /** @type {Record<number, LeanToken[]>} */ (this.cache.tactic_block_info);
        const nodes = this.construct_prefix_tree();
        let physic_index = 0;
        let logic_index = 0;
        for (const node of nodes) {
            node.traverse((n) => {
                /** @type {ParserPrefixExpr[] | null} */
                let args;
                if (n.parent) args = n.parent.args;
                else args = nodes;
                const i = args.indexOf(n);
                if (i > 0) {
                    for (let j = i - 1; j >= 0; j--) {
                        const size = args[j].size();
                        const pi = /** @type {{ physic_index?: number }} */ (args[j].cache).physic_index ?? 0;
                        if (pi + size === physic_index) {
                            const fc = /** @type {LeanToken} */ (args[j].func);
                            if (!fc.cache) fc.cache = {};
                            const idx = /** @type {{ index?: number }} */ (fc.cache).index ?? 0;
                            logic_index = Math.max(logic_index, idx + size);
                        }
                    }
                } else if (n.parent && /** @type {LeanToken} */ (n.parent.func).is_parallel_operator()) {
                    logic_index++;
                }
                const f = /** @type {LeanToken} */ (n.func);
                if (!f.cache) f.cache = {};
                f.cache.index = logic_index;
                f.cache.size = n.size();
                n.cache.physic_index = physic_index;
                physic_index++;
            });
        }
        const tokens = this.tokens_space_separated();
        /** @type {Record<number, LeanToken[]>} */
        const map = {};
        for (let ti = tokens.length - 1; ti >= 0; ti--) {
            const token = tokens[ti];
            if (!token.cache) token.cache = {};
            if (token.is_parallel_operator()) {
                const sz = /** @type {{ size?: number }} */ (token.cache).size ?? 1;
                token.cache.size = sz - 1;
            }
            const idx = /** @type {{ index?: number }} */ (token.cache).index ?? 0;
            if (!map[idx]) map[idx] = [];
            map[idx].push(token);
        }
        this.cache.tactic_block_info = map;
        return map;
    }

    tokens_space_separated() {
        if (!this.cache) this.cache = {};
        if (this.cache.tokens_space_separated != null)
            return /** @type {LeanToken[]} */ (this.cache.tokens_space_separated);
        const tokens = [];
        for (const arg of this.args) {
            if (arg instanceof L.LeanToken) tokens.push(arg);
            else if (arg instanceof L.LeanAngleBracket) tokens.push(...arg.tokens_comma_separated());
            else {
                this.cache.tokens_space_separated = [];
                return [];
            }
        }
        this.cache.tokens_space_separated = tokens;
        return tokens;
    }

    unique_token(indent) {
        const tokens = this.tokens_space_separated();
        if (!tokens.length) return undefined;
        const texts = tokens.map((t) => t.text);
        if (new Set(texts).size !== 1) return undefined;
        const token = tokens[0].clone();
        token.indent = indent;
        return token;
    }
}

export class LeanArgsNewLineSeparated extends LeanArgs {
    static { this.register(); }
    static lineStartsAtChild = true;

    get stack_priority() {
        const parent = this.parent;
        if (parent instanceof L.LeanCalc) return L.LeanAssign.input_priority - 1;
        if (parent instanceof LeanArgsIndented) {
            const gp = parent.parent;
            if (gp instanceof L.LeanQuantifier) return 51;
            // `∫ ω, f\n    ∂μ = g` — relational after a measure continuation must close the
            // integral (`(∫ … ∂μ) = g`), not bind inside the newline list (stack 47 < Eq 50).
            if (gp instanceof L.Lean_int) {
                // `∫ y, f\n    ∂μ - ∫ g` — once the continuation is the measure, `+` / `-`
                // close the integral. A still-open integrand keeps the lower stack so
                // `∫ y, f\n    + g ∂μ` stays inside the body.
                let last = null;
                for (let i = this.args.length - 1; i >= 0; i--) {
                    if (!(this.args[i] instanceof L.LeanCaret)) { last = this.args[i]; break; }
                }
                if (last instanceof L.Lean_partial && !last.scope) return 1024;
                return L.LeanRelational.input_priority + 1;
            }
            if (gp instanceof L.LeanCalc) return L.LeanAssign.input_priority - 1;
        }
        return 47;
    }

    insert_if(caret) {
        if (!(caret instanceof L.LeanCaret)) return undefined;
        const last = this.args[this.args.length - 1];
        if (last !== caret) return undefined;
        this.replace(caret, new L.LeanIte([caret], caret.indent, caret.level));
        return caret;
    }

    insert(caret, func, type) {
        const last = this.args[this.args.length - 1];
        if (last === caret && caret instanceof L.LeanCaret) {
            const Ctor = typeof func === 'string' ? L[func] : func;
            this.replace(caret, new Ctor(caret, caret.indent, caret.level));
            return caret;
        }
        if (this.parent) return this.parent.insert(this, func, type);
    }

    insert_newline(caret, newline_count, indent, next) {
        if (this.indent > indent) {
            if (caret instanceof L.LeanParenthesis && next === ':') return caret;
            return super.insert_newline(caret, newline_count, indent, next);
        }
        if (this.indent < indent) {
            // A qualified function on its own RHS line takes the indented
            // parenthesized operands before a trailing infix operator binds.
            if (this.parent instanceof L.LeanAssign && this.args.length === 1 && next === '(') {
                const arg = LeanArgsSpaceSeparated.continueQualifiedCall(this, this.args[0], indent, newline_count);
                if (arg) return arg;
            }
            // Multiline app already has ≥2 lines: next indented line is another arg,
            // not nested under a bare Property/Parenthesis (e.g. `(x).isLt` then more args).
            if (this.args.length >= 2) {
                const c = new L.LeanCaret(indent, caret.level).stampFollowingLine(newline_count - 1);
                this.push(c);
                return c;
            }
            const $new = this.push_args_indented(indent, newline_count);
            if ($new) return $new;
            const c = new L.LeanCaret(indent, caret.level).stampFollowingLine(newline_count - 1);
            this.push(c);
            return c;
        }
        const last = this.args[this.args.length - 1];
        // `:=\n-- proof\nby` — the caret after the comment is the `by`, not a blank line.
        // `:=\n-- proof\nvariational` — a term proof fills that same caret.
        if (last === caret && caret instanceof L.LeanCaret && (next === 'by' || next === 'calc')) {
            caret.indent = indent;
            caret.stampFollowingLine(newline_count - 1);
            return caret;
        }
        if (last === caret && caret instanceof L.LeanCaret) {
            const prev = this.args[this.args.length - 2];
            if (prev instanceof L.LeanLineComment && prev.text === 'proof') {
                caret.indent = indent;
                caret.stampFollowingLine(newline_count - 1);
                return caret;
            }
        }
        if (leanIsInfixContinue(next)) {
            // `term\n    | cond` / `p\n    ∧ q` — the operator opens the next line.
            // A caret here is only indent spaces, which the line check treats as empty.
            let host = last;
            if (host === caret && host instanceof L.LeanCaret) {
                host = this.args[this.args.length - 2];
                this.args.pop();
                caret.parent = null;
            }
            if (host && !(host instanceof L.LeanCaret)) {
                host.pendingOpLead = indent;
                return host;
            }
        }
        if (last === caret) {
            // A blank line before the next binder is a gap, not its own caret.
            // An empty caret inside this list has no rendered span.
            const blanks = Math.max(0, newline_count - 1);
            caret = new L.LeanCaret(indent, caret.level).stampFollowingLine(blanks);
            if (blanks) caret.leadingBlanks = blanks;
            this.push(caret);
            return caret;
        }
        throw new Error(`LeanArgsNewLineSeparated.insert_newline: unexpected for ${this.constructor.name}`);
    }

    replace(oldNode, newNode) {
        const blanks = oldNode?.leadingBlanks || 0;
        super.replace(oldNode, newNode);
        if (!blanks) return;
        const host = (Array.isArray(newNode) ? newNode : [newNode]).find((n) => n && typeof n === 'object');
        if (host) host.leadingBlanks = (host.leadingBlanks || 0) + blanks;
    }

    is_indented() {
        return false;
    }

    latexFormat() {
        const n = this.args.length;
        if (n === 0) return '';
        if (n === 1) return '%s';
        const stmt = Array(n).fill('&{%s}&& ').join('\\\\\n');
        const p = this.parent;
        let align = (p instanceof L.LeanStatements) ? 'align*' : 'aligned';
        return `\\begin{${align}}\n${stmt}\n\\end{${align}}`;
    }

    /**
     * A trailing `… -- note` at the end of one of these lines (e.g. after a lemma-signature binder
     * `(h₁ : …) -- note`): the comment becomes its own line here, indented like that line, instead
     * of bubbling up to the enclosing `LeanStatements` and detaching every following line.
     */
    push_line_comment(comment) {
        const last = this.args[this.args.length - 1];
        const line = new L.LeanLineComment(comment, last ? last.indent : this.indent, this.level);
        this.push(line);
        return line;
    }

    push_newlines(newline_count) {
        for (let i = 0; i < newline_count; ++i) {
            // Args already placed occupy the earlier lines of this break.
            const caret = new L.LeanCaret(this.indent, this.level).stampFollowingLine(this.args.length);
            this.push(caret);
        }
        return this.args[this.args.length - 1];
    }

    relocate_last_comment() {
        for (let index = this.args.length - 1; index >= 0; --index) {
            const end = this.args[index];
            if (end instanceof L.LeanCaret || end.is_comment()) {
                let self = this;
                let parent = null;
                while (self) {
                    parent = self.parent;
                    if (parent instanceof L.LeanStatements) break;
                    self = parent;
                }
                if (parent) {
                    const last = this.args.pop();
                    const index = parent.args.indexOf(self);
                    parent.args.splice(index + 1, 0, last);
                    last.parent = parent;
                    return parent.relocate_last_comment();
                }
            } else {
                return end.relocate_last_comment();
            }
        }
    }

    strFormat() {
        const n = this.args.length;
        if (n === 0) return '';
        return this.args.map((arg, i) => {
            const gap = arg?.leadingBlanks || 0;
            // `(h₁ : …) -- note` is one source line. The comment is the next
            // argument, born on that same line; a separator newline would
            // print it one line later than its stamp.
            const prev = i > 0 ? this.args[i - 1] : null;
            if (
                gap === 0 &&
                arg instanceof L.LeanLineComment &&
                prev &&
                Lean.lastSourceLine(prev) === arg.line
            )
                return ' %s';
            return (i === 0 ? '\n'.repeat(gap) : '\n' + '\n'.repeat(gap)) + '%s';
        }).join('');
    }
}

export class LeanArgsIndented extends LeanBinary {
    static { this.register(); }

    // Rejoin continuation lines before assigning leaves or entering binders.
    // Only copy the affected spine: constructors with existing children would
    // reparent them and change subsequent reprinting and line accounting.
    static joinTerms(left, right) {
        const copy = (node, ...args) => {
            const view = node.clone();
            view.args = args;
            return view;
        };
        const infix = n => n instanceof L.LeanBinaryBoolean || n instanceof L.LeanArithmetic ||
            n instanceof L.LeanSetOperator;
        if (left instanceof L.LeanCaret) return right;
        if (left instanceof L.LeanFun && !left.is_match_lambda) {
            const arrow = left.args[0];
            if (arrow instanceof L.LeanRightarrow)
                return copy(left, copy(arrow, arrow.lhs, LeanArgsIndented.joinTerms(arrow.rhs, right)));
        }
        // Application binds tighter than infix operators on either line.
        // A trailing operator can also have an empty right operand.
        if (infix(left) && (!infix(right) || left.stack_priority < right.constructor.input_priority))
            return copy(left, left.lhs, LeanArgsIndented.joinTerms(left.rhs, right));
        if (infix(right))
            return copy(right, LeanArgsIndented.joinTerms(left, right.lhs), right.rhs);
        const parts = n => n instanceof LeanArgsSpaceSeparated ? n.args : [n];
        const application = new LeanArgsSpaceSeparated([], left.indent, left.level);
        application.args = [...parts(left), ...parts(right)];
        return application;
    }

    toJSON(ctx = { leaves: new Map() }) {
        const lines = this.rhs instanceof LeanArgsNewLineSeparated ? this.rhs.args : [this.rhs];
        const terms = lines.filter(n => !(n instanceof L.LeanCaret) && !n.is_comment());
        return terms.reduce(LeanArgsIndented.joinTerms, this.lhs).toJSON(ctx);
    }

    /**
     * Built while `currentLine` is still the line before the break
     * (`(\n  body`, `f\n  arg`). An empty left hole does not render, so the
     * text starts at the first real child, same as `LeanArgsNewLineSeparated`.
     */
    static lineStartsAtChild = true;

    get stack_priority() {
        if (this.parent instanceof L.LeanCalc) return 17;
        if (this.parent instanceof L.LeanQuantifier) return L.LeanRelational.input_priority + 1;
        // Measure continuation under `∫` must not trap `=` / `+` / `-`.
        // `∫ y, f\n    ∂μ - ∫ g` is `(∫ y, f ∂μ) - ∫ g`. An open integrand
        // (`∫ y, f\n    + g ∂μ`) keeps the lower stack.
        if (this.parent instanceof L.Lean_int) {
            const rhs = this.rhs;
            const closedMeasure = (node) => {
                if (node instanceof LeanArgsNewLineSeparated) {
                    for (let i = node.args.length - 1; i >= 0; i--) {
                        if (node.args[i] instanceof L.LeanCaret) continue;
                        return node.args[i] instanceof L.Lean_partial && !node.args[i].scope;
                    }
                    return false;
                }
                return node instanceof L.Lean_partial && !node.scope;
            };
            if (closedMeasure(rhs)) return 1024;
            return L.LeanRelational.input_priority + 1;
        }
        return 47;
    }

    insert_newline(caret, newline_count, indent, next) {
        if (this.indent > indent) {
            return super.insert_newline(caret, newline_count, indent, next);
        }
        if (this.indent < indent) {
            const $new = this.push_args_indented(indent, newline_count);
            if ($new) return $new;
            this.rhs = new LeanArgsNewLineSeparated([caret], indent, caret.level);
            return this.rhs.push_newlines(newline_count);
        }
        // A dedent closes the continuation even when a low-precedence
        // operator such as <| sits between it and the assignment.
        if (this.parent instanceof L.LeanAssign ||
            (this.rhs instanceof LeanArgsNewLineSeparated && indent < this.rhs.indent)) {
            return super.insert_newline(caret, newline_count, indent, next);
        }
        if ((this.parent instanceof L.LeanTactic || this.parent instanceof L.LeanShow) && !leanIsInfixContinue(next)) {
            return super.insert_newline(caret, newline_count, indent, next);
        }
        // `∫ ω, f ω\n    ∂μ` integrand (see `Lean_int.continueMeasure`): a line that is not deeper ends the integral.
        if (this.parent instanceof L.Lean_int && this.parent.scope === this) {
            return super.insert_newline(caret, newline_count, indent, next);
        }
        // `calc first\n    _ = c := q\n  exact h` — only a `_` step continues the calc at this column.
        if (this.parent instanceof L.LeanCalc && next !== '_') {
            return super.insert_newline(caret, newline_count, indent, next);
        }
        const last = this.args[this.args.length - 1];
        if (last === caret) {
            for (let i = 0; i < newline_count; ++i) {
                caret = new L.LeanCaret(indent, caret.level).stampFollowingLine(i);
                this.push(caret);
            }
            return caret;
        }
        throw new Error(`LeanArgsIndented.insert_newline is unexpected for ${this.constructor.name}`);
    }

    is_indented() {
        const p = this.parent;
        return (
            p instanceof L.LeanStatements ||
            p instanceof LeanArgsNewLineSeparated ||
            L.LeanArgsCommaSeparated.startsNewLine(this) ||
            (p instanceof L.LeanAssign && p.sep() === '\n')
        );
    }

    /**
     * `f\n  (g\n    (h x))` — a function applied to a single argument on the next line
     * (the argument itself may again be a multi-line application).
     */
    isMultilineApplication() {
        const {lhs, rhs} = this;
        if (!(lhs instanceof L.LeanToken || lhs instanceof L.LeanProperty)) return false;
        if (rhs instanceof L.LeanParenthesis) return true;
        return rhs instanceof LeanArgsNewLineSeparated &&
            rhs.args.filter((a) => !(a instanceof L.LeanCaret)).length === 1 &&
            rhs.args[0] instanceof L.LeanParenthesis;
    }

    /**
     * Multiline two-sided interval. Common shapes:
     * - `Finset.Ico a\n  b` → `ArgsIndented(SpaceSeparated(Ico, a), b)`
     * - `x ∈ Finset.Ico a\n  b` → `ArgsIndented(Lean_in(x, SpaceSeparated(Ico, a)), b)`
     *   (newline after the first bound; SpaceSeparated stays length 2).
     * @returns {{ctor: string, format: string, a: import('./base.js').Lean, b: import('./base.js').Lean, membership: import('./base.js').Lean | null, inOp: string | null} | null}
     */
    splitIntervalOperands() {
        const {lhs} = this;
        /** @type {LeanArgsSpaceSeparated | null} */
        let space = null;
        /** @type {import('./base.js').Lean | null} */
        let membership = null;
        /** @type {string | null} */
        let inOp = null;
        if (lhs instanceof LeanArgsSpaceSeparated && lhs.args.length === 2) {
            space = lhs;
        } else if (
            (lhs instanceof L.Lean_in || lhs instanceof L.Lean_notin) &&
            lhs.rhs instanceof LeanArgsSpaceSeparated &&
            lhs.rhs.args.length === 2
        ) {
            space = lhs.rhs;
            membership = lhs.lhs;
            inOp = lhs instanceof L.Lean_notin ? '\\notin' : '\\in';
        } else {
            return null;
        }
        const ctor = space.intervalCtor();
        if (!ctor) return null;
        let format = null;
        switch (ctor) {
            case 'Ioc':
                format = '\\left(%s, %s\\right]';
                break;
            case 'Ioo':
                format = '\\left(%s, %s\\right)';
                break;
            case 'Icc':
                format = '\\left[%s, %s\\right]';
                break;
            case 'Ico':
                format = '\\left[%s, %s\\right)';
                break;
            default:
                return null;
        }
        let b = this.rhs;
        if (b instanceof LeanArgsNewLineSeparated) {
            const parts = b.args.filter((x) => !(x instanceof L.LeanCaret));
            if (parts.length !== 1) return null;
            b = parts[0];
        }
        return {ctor, format, a: space.args[1], b, membership, inOp};
    }

    latexFormat() {
        const split = this.splitIntervalOperands();
        if (split) {
            if (split.membership != null)
                return `{%s} ${split.inOp} {${split.format}}`;
            return split.format;
        }
        // LaTeX ignores the newline; without a space the head and argument run together.
        if (this.isMultilineApplication()) return '%s\\ %s';
        // KaTeX display math ignores a raw newline, so
        // `let Δ := b² - 4 * a * c` followed by `x ∈ …` renders as `4acx`.
        return '\\begin{aligned}&%s\\\\&%s\\end{aligned}';
    }

    latexArgs(syntax) {
        const split = this.splitIntervalOperands();
        if (split) {
            if (syntax) syntax[split.ctor] = true;
            const peel = (arg) => L.LeanParenthesis.peelLatex(arg);
            const bounds = [peel(split.a).toLatex(syntax), peel(split.b).toLatex(syntax)];
            if (split.membership != null) {
                const elem = L.Lean_in.peelLatexElem(split.membership);
                return [elem.toLatex(syntax), ...bounds];
            }
            return bounds;
        }
        return super.latexArgs(syntax);
    }

    relocate_last_comment() {
        for (let index = this.args.length - 1; index >= 0; --index) {
            const end = this.args[index];
            if (end instanceof L.LeanCaret || end.is_comment()) {
                let self = this;
                let parent = null;
                while (self) {
                    parent = self.parent;
                    if (parent instanceof L.LeanStatements) break;
                    self = parent;
                }
                if (parent) {
                    const last = this.args.pop();
                    const index = parent.args.indexOf(self);
                    parent.args.splice(index + 1, 0, last);
                    last.parent = parent;
                    return parent.relocate_last_comment();
                }
            } else {
                return end.relocate_last_comment();
            }
        }
    }

    sep() {
        return '\n';
    }

    strFormat() {
        const sep = this.sep();
        return `%s${sep}%s`;
    }
}

/**
 * `{ a, b with … }` / `{ a,\n  b with … }`: the comma list is the base of a
 * structure update, not a field list. Wrap it like the single-term base in
 * `{ s with … }` instead of letting the modifier escape the brace (or throwing
 * from the newline-separated comma group).
 */
function insertStructUpdate(owner, caret, func, type) {
    if (func !== 'LeanWith' || type !== 'modifier') return undefined;
    const brace = owner.parent;
    if (!(brace instanceof L.LeanBrace) || brace.arg !== owner) return undefined;
    const c = new L.LeanCaret(brace.indent, caret.level);
    const withNode = new L[func](c, brace.indent, c.level);
    brace.arg = new L.LeanArgsSpaceSeparated([owner, withNode], brace.indent, c.level);
    return c;
}

export class LeanArgsCommaSeparated extends LeanArgs {
    static { this.register(); }

    /**
     * A continuation row (`a,\n  b`) is built while `currentLine` is still the
     * comma's line, so `_birthLine` is one early. The text starts at the first
     * item, same as `LeanArgsNewLineSeparated`.
     */
    static lineStartsAtChild = true;

    /** `newlineBehind[i]` records a line break after `args[i]`. */
    constructor(args, indent, level, parent = null) {
        super(args, indent, level, parent);
        this.newlineBehind = args.map(() => false);
    }

    get hasNewline() {
        return this.newlineBehind.some(Boolean);
    }

    static startsNewLine(node) {
        const parent = node?.parent;
        if (!(parent instanceof LeanArgsCommaSeparated)) return false;
        const index = parent.args.indexOf(node);
        return index > 0 && parent.newlineBehind[index - 1] === true;
    }

    /**
     * Under LeanBar: LeanColon input priority; else one less so `:` binds in the right place.
     * GetElem index uses parent `LeanGet*` stack_priority, not this.
     */
    get stack_priority() {
        if (this.hasNewline) return 17;
        if (this.parent instanceof L.LeanBar) return L.LeanColon.input_priority;
        return L.LeanColon.input_priority - 1;
    }

    push(arg) {
        super.push(arg);
        this.newlineBehind.push(false);
    }

    unshift(arg) {
        super.unshift(arg);
        this.newlineBehind.unshift(false);
    }

    replace(oldNode, newNode) {
        const index = this.args.indexOf(oldNode);
        const flag = this.newlineBehind[index] ?? false;
        super.replace(oldNode, newNode);
        const count = Array.isArray(newNode) ? newNode.length : 1;
        this.newlineBehind.splice(index, 1, ...Array.from({ length: count }, (_, i) => i === 0 ? flag : false));
    }

    clone() {
        const copy = super.clone();
        copy.newlineBehind = [...this.newlineBehind];
        return copy;
    }

    removeChild(node, deleteFlag = null) {
        const index = this.args.indexOf(node);
        if (index >= 0) this.newlineBehind.splice(index, 1);
        return super.removeChild(node, deleteFlag);
    }

    insert(caret, func, type) {
        const structUpdate = insertStructUpdate(this, caret, func, type);
        if (structUpdate) return structUpdate;
        const last = this.args[this.args.length - 1];
        if (last === caret) {
            if (caret instanceof L.LeanCaret) {
                const Ctor = typeof func === 'string' ? L[func] : func;
                this.replace(caret, new Ctor(caret, caret.indent, caret.level));
                return caret;
            }
            if (this.parent) return this.parent.insert(this, func, type);
        }
    }

    insert_comma(caret) {
        caret = new L.LeanCaret(this.indent, caret.level);
        this.push(caret);
        return caret;
    }

    /**
     * Trailing comma then newline inside `[…]` / `⟨…⟩`: keep one flat comma
     * list and record the break after the preceding item. Sibling items keep
     * the incoming indent — do not bump by +2.
     */
    insert_newline(caret, newline_count, indent, next) {
        if (caret instanceof L.LeanCaret && this.args[this.args.length - 1] === caret) {
            if (this.indent > indent) {
                return super.insert_newline(caret, newline_count, indent, next);
            }
            // `{ a := 1,⏎ b := 2 }`: fields of a structure-instance literal, not a multi-line comma list
            if (L.LeanBrace.isStructInstOwner(this.parent) && L.LeanBrace.isStructInstField(this)) {
                this.args.pop();
                this.newlineBehind.pop();
                this.trailingComma = true;
                return this.parent.insert_newline(this, newline_count, indent, next);
            }
            this.args.pop();
            this.newlineBehind.pop();
            if (this.args.length) this.newlineBehind[this.args.length - 1] = true;
            const lineCaret = new L.LeanCaret(indent, caret.level);
            this.push(lineCaret);
            return lineCaret;
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    insert_tactic(caret, token) {
        if (caret instanceof L.LeanCaret) return this.insert_word(caret, token);
        throw new Error(`LeanArgsCommaSeparated.insert_tactic: unexpected for ${this.constructor.name}`);
    }

    is_indented() {
        // a field line `x := v,` of a structure-instance body
        if (this.parent instanceof L.LeanStatements && this.parent.structInst === true) return true;
        return false;
    }

    latexFormat() {
        return this.args.map((arg, i) => {
            if (!i) return '{%s}';
            return `${this.newlineBehind[i - 1] ? ',\n' : ', '}{%s}`;
        }).join('');
    }

    /** `a := 1,` before a line break in a structure-instance literal (the dangling caret was dropped). */
    trailingComma = undefined;

    strFormat() {
        // The suffix in a quotation splice `$(...),*` is one grammar token.
        return this.args.map((arg, i) => {
            if (!i) return '%s';
            const prev = this.args[i - 1];
            const splice = arg instanceof L.LeanToken && arg.text === '*' &&
                prev instanceof LeanArgsSpaceSeparated && prev.args[0]?.text === '$';
            const sep = this.newlineBehind[i - 1] ? ',\n' : splice ? ',' : ', ';
            return sep + '%s';
        }).join('') + (this.trailingComma ? ',' : '');
    }

    toJSON(ctx = { leaves: new Map() }) {
        const mapped = this.args.map((arg) => (arg == null ? arg : arg.toJSON(ctx)));
        const scope = this.parent;
        if (scope instanceof L.LeanParenthesis && scope.parent instanceof L.LeanProb &&
            scope.parent.scope === scope && mapped.length > 1) {
            // The comma parser sees x, (y | z), w. In ℙ the bar separates
            // two lists of random variables, with singletons left unwrapped.
            const joint = parts => parts.length === 1 ? parts[0] : { Joint: parts };
            const i = this.args.findIndex(arg => arg instanceof L.LeanCond);
            if (i < 0) return joint(mapped);
            const [left, right] = mapped[i].Cond;
            return { Cond: [
                joint([...mapped.slice(0, i), left]),
                joint([right, ...mapped.slice(i + 1)]),
            ] };
        }
        const trim = (items) => {
            let first = 0;
            let last = items.length;
            while (first < last && items[first] === '') first++;
            while (last > first && items[last - 1] === '') last--;
            return first === 0 && last === items.length ? items : items.slice(first, last);
        };
        // A break between constructor fields in ⟨value, proof⟩ is not a row boundary.
        if (!this.hasNewline || this.parent instanceof L.LeanAngleBracket) return trim(mapped);
        const rows = [[]];
        for (let i = 0; i < mapped.length; i++) {
            rows[rows.length - 1].push(mapped[i]);
            if (this.newlineBehind[i]) rows.push([]);
        }
        return rows.map(trim);
    }

    tokens_comma_separated() {
        const tokens = [];
        for (const arg of this.args) {
            if (arg instanceof L.LeanToken) tokens.push(arg);
            else if (arg instanceof L.LeanAngleBracket) tokens.push(...arg.tokens_comma_separated());
        }
        return tokens;
    }
}

export class LeanSemicolon extends LeanArgs {
    static { this.register(); }

    get stack_priority() {
        return L.LeanColon.input_priority - 1;
    }

    /** Keep semicolon notation identity (`K[T;T⁻¹]`) in the JSON fingerprint. */
    toJSON(ctx = { leaves: new Map() }) {
        return {
            [this.constructor.name.replace(/^Lean_?/, '')]: this.args.map((arg) => (arg == null ? arg : arg.toJSON(ctx))),
        };
    }

    insert(caret, func, type) {
        const last = this.args[this.args.length - 1];
        if (last === caret) {
            if (caret instanceof L.LeanCaret) {
                const Ctor = typeof func === 'string' ? L[func] : func;
                this.replace(caret, new Ctor(caret, caret.indent, caret.level));
                return caret;
            }
            if (this.parent) return this.parent.insert(this, func, type);
        }
    }

    insert_semicolon(caret) {
        const c = new L.LeanCaret(this.indent, caret.level);
        this.push(c);
        return c;
    }

    insert_tactic(caret, type) {
        if (caret instanceof L.LeanCaret) {
            const p = this.parent;
            if ((p instanceof L.LeanTactic && p.is_inline_tactic_block()) || p instanceof L.LeanBy || p instanceof L.LeanStatements
                || p instanceof L.LeanTacticBlock) {
                this.replace(caret, new L.LeanTactic(type, caret, this.indent, caret.level));
                return caret;
            }
            return this.insert_word(caret, type);
        }
        throw new Error(`LeanSemicolon.insert_tactic: unexpected for ${this.constructor.name}`);
    }

    is_indented() {
        const p = this.parent;
        return p instanceof L.LeanStatements && this.indent > 0 || p instanceof L.LeanBy && this.indent > p.indent;
    }

    latexFormat() {
        return Array(this.args.length)
            .fill('{%s}')
            .join('; ');
    }

    strFormat() {
        // `K[T;T⁻¹]` is one notation atom (parsed as `LeanGet`). A space after `;`
        // is not that notation. Tactic sequences (`simp; exact`) keep the space.
        const tight = this.parent instanceof L.LeanBracket || this.parent instanceof L.LeanGet;
        return Array(this.args.length).fill('%s').join(tight ? ';' : '; ');
    }
}
