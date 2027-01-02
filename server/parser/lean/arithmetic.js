/**
 * Arithmetic operator family: binaries under `LeanArithmetic` (add, sub, mul,
 * div, pow, matmul, `×`, bit ops, modular, append) plus the unary helpers
 * that only serve this family.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import '../../../client/js/py.js';
import { LeanBinary, LeanUnary } from './abstract.js';
import { PostUnary } from './utility.js';
import { Lean, jsonHead } from './base.js';

const L = Lean.classes;

/**
 * `x ^ n` with a literal exponent n ∈ {2, 3, 4} shares a search fingerprint
 * head with the postfix notation `xⁿ` (Square / Cube / Tesseract). Exponents
 * outside this set keep the `Pow` head. Mirrors `power()` in
 * server/lean/structToFingerprint.js — keep the two in sync.
 */
const POW_LITERAL_NOTATION = { '2': 'Square', '3': 'Cube', '4': 'Tesseract' };

export class LeanArithmetic extends LeanBinary {
    static { this.register(); }

    static input_priority = 67;

    insert_newline(caret, newline_count, indent, next) {
        if (caret instanceof L.LeanCaret) {
            // `*\n      rhs`: the hole was opened on the operator line. The
            // next term starts at the column of this continuation.
            caret.indent = indent;
            return caret;
        }
        // `x * cos\n    + y * sin` — `+` extends this term. Bubbling would make
        // the `+` a fresh caret, and `base.js` would parse it as unary `LeanPlus`.
        if (next === '+' && caret === this.rhs) {
            this.pendingOpLead = indent;
            return this;
        }
        if (caret === this.rhs && next === '(' && indent > caret.indent) {
            const arg = L.LeanArgsSpaceSeparated.continueQualifiedCall(this, caret, indent, newline_count);
            if (arg) return arg;
        }
        return this.parent.insert_newline(this, newline_count, indent, next);
    }

    sep() {
        if (typeof this.opLeadIndent === 'number') return ' ';
        const lhsEnd = Lean.lastSourceLine(this.lhs);
        const rhsLine = this.rhs?.line;
        if (lhsEnd >= 0 && typeof rhsLine === 'number' && rhsLine > lhsEnd) return '\n';
        return ' ';
    }

    strFormat() {
        return this.opJoin(this.operator);
    }

    /**
     * Big operators (sum/prod/...) as arithmetic operands need parens so echo
     * round-trip keeps binder `:` from being misparsed (e.g. inside `have` types:
     * `a * sum i : Fin m, e` -> unexpected identifier). Do not reparent the AST.
     */
    strArgs() {
        return this.args.map((arg) => (arg instanceof L.LeanBigOperator ? `(${arg})` : arg));
    }

}

export class LeanAdd extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 65;

    get command() {
        return '+';
    }

    get operator() {
        return '+';
    }

}

export class LeanSub extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 65;

    get command() {
        return '-';
    }

    get operator() {
        return '-';
    }

}

export class LeanMul extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 70;
    static input_priorities = {'ᵥ' : 73}; // Mathlib's `*ᵥ` and `ᵥ*`.

    get stack_priority() {
        return LeanMul.input_priorities[this.subscript] ?? super.stack_priority;
    }

    get pathToken() {
        if (this.subscript === 'ᵥ') {
            // `ᵥ*ᵥ` is the vector outer product (`OuterProduct.outerProduct` =
            // `Matrix.vecMulVec`); keep one head instead of `VecMul` + a `ᵥ` atom.
            if (this.isOuterProduct) return 'VecMulVec';
            return this.isLeftSubscript ? 'VecMul' : 'MulVec';
        }
        return 'Mul';
    }

    get command() {
        if (this.subscript) {
            const map = L.LeanToken.subscript;
            const inner = [...this.subscript]
                .map((ch) => (map[ch] !== undefined ? map[ch] : ch))
                .join('');
            if (this.isOuterProduct)
                return `\\;{}_${inner}\\!{\\color{red}*}_${inner}`;
            return this.isLeftSubscript
                ? `\\;{}_${inner}\\!{\\color{red}*}`
                : `{\\color{red}*}_${inner}`;
        }
        const lhs = this.lhs;
        const rhs = this.rhs;
        // `(A_h : T)` / `(V[h:n] : T)` renders as its content (`A_{h}`, `V_{h:n}`),
        // so classify a cast operand by what is actually shown.
        const peelCast = (n) =>
            n instanceof L.LeanParenthesis && n.isLatexArgAscription() ? n.latexContentArg().lhs : n;
        const lhsShown = peelCast(lhs);
        const rhsShown = peelCast(rhs);
        // `A`, `A_h`, `d_z`: one letter with an optional subscript. Two such
        // factors side by side (`A_hV`) read as a single identifier, so they keep
        // an explicit operator; a numeric literal still juxtaposes (`2 x`).
        const letterAtom = (n) =>
            n instanceof L.LeanToken && /^\p{L}(_[\p{L}\p{N}]+)?$/u.test(n.text);
        // `«W^q»` is one identifier written in guillemets, so `Z «W^q»` would read
        // as the single symbol `ZW^q`. A bare space is not an option either: in this
        // grammar it already means application (`Q Z` → `{Q}\ {Z}`), so a product
        // between identifier-like factors keeps the explicit operator.
        const quotedAtom = (n) =>
            n instanceof L.LeanDoubleAngleQuotation && n.arg instanceof L.LeanToken;
        const factorAtom = (n) => letterAtom(n) || quotedAtom(n);
        const factorialPower = (n) =>
            n instanceof L.LeanArgsSpaceSeparated && !!n.factorialPowerLatexFormat();
        if (
            (rhs instanceof L.LeanParenthesis && rhs.arg instanceof LeanDiv) ||
            // Adjacent stack binders look like a single nested stack after cast elision.
            (lhsShown instanceof L.LeanStack && rhsShown instanceof L.LeanStack) ||
            // A cast can elide to a numeric literal (`(1 : T)` → `1`), and
            // juxtaposing `-∞ 1` or `2 3` would merge the symbols.
            (rhsShown instanceof L.LeanToken && /^\d+$/.test(rhsShown.text)) ||
            // any operator with a visible symbol (`•`, `*ᵥ`, `^`, …): juxtaposing
            // `a • 1` and `b • 1` would read as one term (`a • 1b • 1`)
            (rhs instanceof LeanArithmetic && !!rhs.command) ||
            (lhs instanceof LeanArithmetic && !!lhs.command) ||
            lhs.is_space_separated() ||
            lhs instanceof LeanFDiv ||
            rhs instanceof LeanPow ||
            // postfix † / T read as one symbol when juxtaposed (`L L†`); same as LeanPow
            rhs instanceof LeanAdjoint ||
            rhs instanceof LeanTranspose ||
            lhs instanceof LeanModular ||
            // juxtaposition would read as function application / swallow the lambda
            rhs instanceof L.LeanFun ||
            (lhs instanceof L.LeanParenthesis && lhs.arg instanceof L.LeanFun) ||
            (rhs.is_space_separated() && !(lhs instanceof L.LeanToken)) ||
            // `x.item * y.item` — two field accesses side by side read as one term
            (lhs instanceof L.LeanProperty && rhs instanceof L.LeanProperty) ||
            // `c₀ * h[k]` / `B * n.descFactorial e` — a vanished space reads as one symbol
            // (`c₀h_k`, `Bn^{\underline{e}}`); same once a cast elides to the access
            lhsShown instanceof L.LeanGet ||
            rhsShown instanceof L.LeanGet ||
            (factorAtom(lhsShown) && factorAtom(rhsShown)) ||
            factorialPower(lhs) ||
            factorialPower(rhs)
        ) {
            return '\\cdot';
        }
        if (
            (lhs instanceof L.LeanToken &&
                (rhs.is_space_separated() || (rhs instanceof L.LeanToken && rhs.starts_with_2_letters()))) ||
            (lhs instanceof L.LeanToken && lhs.ends_with_2_letters() && rhs instanceof L.LeanToken) ||
            lhs instanceof L.LeanProperty ||
            rhs instanceof L.LeanProperty
        ) {
            return '\\ ';
        }
        return '';
    }

    get operator() {
        if (!this.subscript) return '*';
        if (this.isOuterProduct) return `${this.subscript}*${this.subscript}`;
        return this.isLeftSubscript ? `${this.subscript}*` : `*${this.subscript}`;
    }

    latexArgs(syntax) {
        let lhs = this.lhs;
        let rhs = this.rhs;
        const level = this.level;
        if (rhs instanceof L.LeanParenthesis && rhs.arg instanceof LeanDiv) {
            rhs = rhs.arg;
        } else if (rhs instanceof LeanNeg) {
            rhs = new L.LeanParenthesis(rhs, this.indent, level);
            rhs.is_closed = true;
        }
        // A negative leading factor needs no grouping: TeX reads `-x y` as
        // `(-x)y`. Drop both the source pair of `(-x) * y` and the old
        // synthesized `LeanParenthesis` wrapper around a bare `-x`.
        if (lhs instanceof L.LeanParenthesis && (lhs.arg instanceof LeanDiv || lhs.arg instanceof LeanNeg)) {
            lhs = lhs.arg;
        }
        return [lhs.toLatex(syntax), rhs.toLatex(syntax)];
    }

    latexFormat() {
        const {command} = this;
        return `%s ${command} %s`;
    }

}

export class Lean_times extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 72;

    get pathToken() {
        return 'Prod';
    }

    /**
     * Lean declares `×` as `infixr:35`, so `a × b × c` means `a × (b × c)`.
     * The generic binary path nests equal-precedence operators to the left;
     * for a plain `×` that follows a plain `×`, wrap the current right operand
     * instead so the AST itself is right-associative. `×ˢ` / `×ₖ` are excluded
     * (their nodes carry a superscript/subscript and keep the old shape).
     */
    push_binary(Ctor, skipBraceShortcut = false, script, opts = {}) {
        if (opts?.rightAssoc && Ctor === Lean_times && this.rhs
            && !this.superscript && !this.subscript) {
            const indent = this.rhs.indent;
            const level = this.rhs.level;
            const caret = new L.LeanCaret(indent, level);
            this.rhs = new Ctor(this.rhs, caret, indent, level);
            return caret;
        }
        return super.push_binary(Ctor, skipBraceShortcut, script, opts);
    }

    /** @type {string | null} */
    superscript = null;

    /** `×ₖ` — the subscript letter (e.g. the `ₖ` in the kernel product). */
    subscript = '';

    get operator() {
        if (this.superscript) return `×${this.superscript}`;
        return this.subscript ? `×${this.subscript}` : '×';
    }

    get command() {
        if (!this.subscript) return '\\times';
        const map = L.LeanToken.subscript;
        const inner = [...this.subscript]
            .map((ch) => (map[ch] !== undefined ? map[ch] : ch))
            .join('');
        return `\\times_{${inner}}`;
    }

    /**
     * `×` is right-associative, so `A × B × C` cascades through the right-hand
     * `Prod` and flattens to one `Prod` in the JSON fingerprint. Explicit left
     * grouping `(A × B) × C` is `ProdProd`, not a cascade, and stays nested.
     */
    toJSON(ctx = { leaves: new Map() }) {
        const parts = [];
        let node = this;
        for (;;) {
            parts.push(node.lhs.toJSON(ctx));
            let rhs = node.rhs;
            while (rhs instanceof L.LeanParenthesis) {
                let inner = rhs.arg;
                while (inner instanceof L.LeanParenthesis) inner = inner.arg;
                if (!(inner instanceof Lean_times)) break;
                rhs = inner;
            }
            if (rhs instanceof Lean_times) {
                node = rhs;
                continue;
            }
            parts.push(rhs.toJSON(ctx));
            return { [this.pathToken]: parts };
        }
    }
}

export class LeanMatMul extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 70;

    /** `ᵒ` on `⊗ᵒ` (outer product). Glued to `⊗`; a space would not be the infix. */
    superscript = '';

    get operator() {
        return this.superscript ? `⊗${this.superscript}` : '@';
    }

    get pathToken() {
        return "Dot";
    }

    get command() {
        if (this.superscript === 'ᵒ') return '{\\color{red}\\times}^{\\circ}';
        return '{\\color{red}\\times}';
    }

    isMatMulContext() {
        return true;
    }
}

export class Lean_bullet extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 73;

    get operator() {
        return '•';
    }

    get pathToken() {
        return "SMul";
    }

}

export class Lean_odot extends LeanArithmetic {
    static { this.register(); }

    /** `infixl:100 " ⊙ " => ODot.odot` (Mathlib `Matrix.hadamard` uses the same `infixl:100`). */
    static input_priority = 100;

    get operator() {
        return '⊙';
    }
}

export class Lean_otimes extends LeanArithmetic {
    static { this.register(); }
    static input_priority = 100;
    /** Mathlib `⊗ₘ` / `⊗ₖ` (`infixl:100`).*/

    get func() {
        return 'oTimes';
    }

    /** `⊗ₘ` / `⊗ₜ` — the subscript letter (kernel product / `TensorProduct.tmul`). */
    subscript = '';
    /** `⊗[R]` / `⊗ₜ[R]` — bracketed ring parameter (echo intact; elided in LaTeX). */
    modifier = '';

    get operator() {
        let op = this.subscript ? `⊗${this.subscript}` : '⊗';
        if (this.modifier) op += `[${this.modifier}]`;
        return op;
    }

    get command() {
        if (!this.subscript) return '\\otimes';
        const map = L.LeanToken.subscript;
        const inner = [...this.subscript]
            .map((ch) => (map[ch] !== undefined ? map[ch] : ch))
            .join('');
        return `\\otimes_{${inner}}`;
    }
}


export class Lean_oplus extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 30;

    get operator() {
        return '⊕';
    }
}

// Affine base change uses notation:max, tighter than function application.
export class Lean_fracslash extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 100;

    get command() {
        return '/';
    }

    strFormat() {
        if (this.opLeadIndent != null || this.sep() === '\n') return super.strFormat();
        return `%s${this.leftSpace ?? ' '}${this.operator}${this.rightSpace ?? ' '}%s`;
    }
}

export class LeanDiv extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 70;

    get operator() {
        return '/';
    }

    /** Drop a type ascription, then one grouping pair `(e)` but not `(e : T)`. */
    static unwrapLatexDivArg(node) {
        let n = node.peelLatexCoe();
        if (n instanceof L.LeanParenthesis && !(n.arg instanceof L.LeanColon))
            n = n.arg.peelLatexCoe();
        return n;
    }

    /**
     * `a / b / c` stays a slash chain. A quotient denominator is a ratio of
     * quotients, so `a / b / (c / d)` stacks as `\frac{a / b}{c / d}` — the
     * same form as the parenthesized `(a / b) / (c / d)`.
     */
    stacksAsFrac() {
        if (!(this.lhs instanceof LeanDiv)) return true;
        return LeanDiv.unwrapLatexDivArg(this.rhs) instanceof LeanDiv;
    }

    latexArgs(syntax) {
        let lhs = this.lhs.peelLatexCoe();
        let rhs = this.rhs.peelLatexCoe();
        // Peel grouping when this `/` is a stacked fraction, including the
        // chained case `a / b / (c / d)` whose denominator is itself a quotient.
        if (!(lhs instanceof LeanDiv) || this.stacksAsFrac()) {
            if (lhs instanceof L.LeanParenthesis && !(lhs.arg instanceof L.LeanColon))
                lhs = lhs.arg;
            if (rhs instanceof L.LeanParenthesis && !(rhs.arg instanceof L.LeanColon))
                rhs = rhs.arg;
        }
        // Flat / needs parens around low-precedence Add/Sub denominator.
        const wrapFlatRhs = (node, latex) =>
            (node instanceof LeanAdd || node instanceof LeanSub)
                ? ('\\left(' + latex + '\\right)')
                : latex;
        // Nested Div as numerator or denominator of a Div lies flat (inline /),
        // never as a tall stacked frac inside another fraction.
        const flatDiv = (node) => {
            let [a, b] = node.latexArgs(syntax);
            if (!(node.lhs.peelLatexCoe() instanceof LeanDiv)) {
                let r = node.rhs.peelLatexCoe();
                if (r instanceof L.LeanParenthesis && !(r.arg instanceof L.LeanColon))
                    r = r.arg;
                b = wrapFlatRhs(r, b);
            }
            return '\\left. {%s} \\right/ {%s}'.format(a, b);
        };
        const lhsLatex = lhs instanceof LeanDiv ? flatDiv(lhs) : lhs.toLatex(syntax);
        let rhsLatex = rhs instanceof LeanDiv ? flatDiv(rhs) : rhs.toLatex(syntax);
        if (lhs instanceof LeanDiv)
            rhsLatex = wrapFlatRhs(rhs, rhsLatex);
        return [lhsLatex, rhsLatex];
    }

    latexFormat() {
        if (!this.stacksAsFrac()) {
            return '\\left. {%s} \\right/ {%s}';
        }
        return '\\frac {%s} {%s}';
    }

}

export class LeanFDiv extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 70;

    get command() {
        return '/\\!\\!/';
    }

    /**
     * `{x : α // p}` and `{x // p}` are subtype notation. `//` binds tighter
     * than `→`, so the separator is parsed as this node on the right spine of
     * the binder's type. Echo imports `infixl "//" => Int.fdiv`, which makes
     * Lean read a reprinted `//` as division; the separator is printed `=>`
     * and the brace becomes `Subtype (fun …)`.
     */
    isSubtypeSep() {
        if (this.parent instanceof L.LeanBrace && this.parent.arg === this) return true;
        let node = this;
        let parent = this.parent;
        // `:` is binary, but it is the binder, not part of the type spine.
        while (
            parent instanceof L.LeanBinary &&
            !(parent instanceof L.LeanColon) &&
            parent.rhs === node
        ) {
            if (parent instanceof LeanFDiv) return false;
            node = parent;
            parent = parent.parent;
        }
        return (
            parent instanceof L.LeanColon &&
            parent.rhs === node &&
            parent.parent instanceof L.LeanBrace
        );
    }

    get operator() {
        return this.isSubtypeSep() ? '=>' : '//';
    }
}

export class LeanBitAnd extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 68;

    get command() {
        return '\\&';
    }

    get operator() {
        return '&';
    }
}

export class LeanBitwiseAnd extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 60;

    get command() {
        return '\\&\\!\\!\\&\\!\\!\\&';
    }

    get operator() {
        return '&&&';
    }
}

export class LeanBitwiseXor extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 60;

    get command() {
        return '\\^\\^\\^';
    }

    get operator() {
        return '^^^';
    }
}

export class LeanCond extends LeanArithmetic {
    static { this.register(); }

    // Below Eq (50) and ∧ (35): Prob conditional `x = «\sf{x}» | y = «\sf{y}»`
    // must wrap whole equations, not nest `|` inside the first `=`.
    static input_priority = 33;

    get stack_priority() {
        return 32;
    }

    get operator() {
        return '|';
    }

    get command() {
        return '|';
    }

    get pathToken() {
        return "Cond";
    }

    insert_bar(caret, prevToken, next) {
        if (caret instanceof L.LeanToken) {
            const newCaret = new L.LeanCaret(this.indent, caret.level);
            this.replace(caret, new LeanCond(caret, newCaret, this.indent, caret.level));
            return newCaret;
        }
        // A third or later alternative in a `match` arm (`| "a" | "b" | "c" =>`)
        // reaches the already-built `lhs | rhs` with the parsed rhs as caret.
        // Extend the same chain instead of treating the bar as a new node.
        if (caret === this.rhs) {
            const newCaret = new L.LeanCaret(this.indent, caret.level);
            this.rhs = new LeanCond(caret, newCaret, this.indent, caret.level);
            return newCaret;
        }
        if (caret instanceof L.LeanCaret) {
            this.replace(caret, new L.LeanAbs(caret, this.indent, caret.level));
            return caret;
        }
        throw new Error(`LeanCond.insert_bar: unexpected for ${this.constructor.name}`);
    }

    is_indented() {
        return false;
    }

    isProp(vars) {
        return this.lhs instanceof L.Lean_perp && this.lhs.isProp(vars);
    }

    latexArgs(syntax = null) {
        if (this.parent instanceof L.LeanQuantifier) {
            if (!syntax) syntax = {};
            syntax.setOf = true;
        }
        // CondIndep `X ⟂ᵢ[π] Y | Z` is `(X ⟂ᵢ[π] Y) | Z`: the conditioner `Z` is a random variable
        // too (red); `X` / `Y` are coloured by `Lean_perp.latexArgs`. Other `|` uses are untouched.
        if (L.Lean_perp.independenceOf(this.lhs)) L.Lean_perp.markRandomVariableTerm(this.rhs);
        return super.latexArgs(syntax);
    }

    tokens_bar_separated() {
        const tokens = [];
        for (const arg of this.args) {
            if (arg instanceof LeanCond) tokens.push(...arg.tokens_bar_separated());
            else if (arg instanceof L.LeanAngleBracket) {
                const ts = arg.tokens_comma_separated();
                tokens.push(ts.length === 1 ? ts[0] : new L.LeanArgsCommaSeparated(ts, this.indent, this.level));
            }
            else tokens.push(arg);
        }
        return tokens;
    }

    unique_token(indent) {
        let tokens = this.tokens_bar_separated();
        tokens = tokens.map((t) =>
            Array.isArray(t) ? t.filter((x) => x.text !== 'rfl') : t,
        );
        const key = (t) =>
            t instanceof L.LeanToken ? t.text : t.map((x) => x.text).join(',');
        const keys = tokens.map(key);
        if (new Set(keys).size !== 1) return;
        let token = tokens[0];
        if (Array.isArray(token) && token.length === 1) token = token[0];
        if (Array.isArray(token)) {
            const mapped = token.map((x) => {
                const c = x.clone();
                c.indent = indent;
                return c;
            });
            return new L.LeanArgsCommaSeparated(mapped, indent, 0);
        }
        const c = token.clone();
        c.indent = indent;
        return c;
    }
}

export class LeanBitwiseOr extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 55;

    get command() {
        return '|\\!\\!|\\!\\!|';
    }

    get operator() {
        return '|||';
    }
}

export class LeanPow extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 80;

    /** Lean `^` is `infixr:80`: `(a ^ b) ^ c` must keep its pair. */
    static isRightAssociative = true;

    get operator() {
        return '^';
    }

    get command() {
        return '^';
    }

    get stack_priority() {
        return 79;
    }

    /**
     * Search-fingerprint normalization: `x ^ 2` / `x ^ 3` / `x ^ 4` collapse to
     * the `x²` / `x³` / `x⁴` notation heads, so a pasted `x ^ 2` query shares a
     * fingerprint with a stored `x²` document (and vice versa). Every search
     * caller passes a context carrying `binders` (`headsOfQuery`,
     * `lemmaSearchDocuments`, search-result highlighting); the page display JSON
     * calls `.toJSON()` with no context and keeps `Pow`. Literal exponents
     * outside {2, 3, 4} keep `Pow`.
     */
    toJSON(ctx = { leaves: new Map() }) {
        const lhs = this.lhs.toJSON(ctx);
        const rhs = this.rhs.toJSON(ctx);
        if (Array.isArray(ctx.binders)) {
            const head = POW_LITERAL_NOTATION[rhs];
            if (head) return { [head]: [lhs] };
        }
        return { [this.pathToken]: [lhs, rhs] };
    }

    insert_left(caret, func, prevToken) {
        // Lean's iterate token is `^[`. A spaced bracket can be a tensor
        // shape even when its dimensions use × instead of commas.
        const opensExponent = caret === this.rhs && caret instanceof L.LeanCaret && func === 'LeanBracket';
        const next = super.insert_left(caret, func, prevToken);
        if (opensExponent) this.rhs.tightLeft = prevToken === '^';
        return next;
    }

    get isIteration() {
        return this.rhs instanceof L.LeanBracket && this.rhs.tightLeft === true &&
            !(this.rhs.arg instanceof L.LeanArgsCommaSeparated);
    }

    strFormat() {
        return this.isIteration ? '%s^%s' : super.strFormat();
    }

    latexArgs(syntax) {
        let lhs = this.lhs.peelLatexCoe();
        let rhs = this.rhs.peelLatexCoe();
        if (lhs instanceof L.LeanParenthesis) {
            const inner = lhs.arg;
            if (inner instanceof Lean_sqrt || inner instanceof L.LeanPairedGroup ||
                (inner instanceof L.LeanArgsSpaceSeparated && inner.is_Abs()))
                lhs = inner;
        }
        if (rhs instanceof L.LeanParenthesis)
            rhs = rhs.arg;
        // Juxta/app base needs grouping: `a i ^ 2` → `(a i)^2`. Skip when the
        // source already wrapped the app (`(a i) ^ 2`) or absolute value bars delimit it.
        let lhsLatex = lhs.toLatex(syntax);
        if (
            lhs instanceof L.LeanArgsSpaceSeparated &&
            !lhs.is_Abs()
        )
            lhsLatex = `\\left(${lhsLatex}\\right)`;
        // `(-1 : ℝ) ^ n` drops the cast and leaves `-1^n`, which TeX reads as `-(1^n)`.
        else if (lhs instanceof LeanNeg)
            lhsLatex = `\\left(${lhsLatex}\\right)`;
        // `(_ / _) ^ _`: the power applies to the whole quotient, so the base
        // division stays inside parentheses.
        let powBase = lhs;
        if (powBase instanceof L.LeanParenthesis && !(powBase.arg instanceof L.LeanColon))
            powBase = powBase.arg.peelLatexCoe();
        if (powBase instanceof LeanDiv && !lhsLatex.startsWith('\\left('))
            lhsLatex = `\\left(${lhsLatex}\\right)`;
        let rhsLatex;
        if (rhs instanceof LeanDiv) {
            // An exponent prints `/` flat. A sum denominator then needs
            // parentheses, or `1 / (1 + x)` reads as `1 / 1 + x`.
            let [num, denom] = rhs.latexArgs(syntax);
            const wrapSum = (node, latex) => {
                let inner = node?.peelLatexCoe?.() ?? node;
                if (inner instanceof L.LeanParenthesis && !(inner.arg instanceof L.LeanColon))
                    inner = inner.arg.peelLatexCoe();
                return (inner instanceof LeanAdd || inner instanceof LeanSub)
                    ? ('\\left(' + latex + '\\right)')
                    : latex;
            };
            num = wrapSum(rhs.lhs, num);
            denom = wrapSum(rhs.rhs, denom);
            rhsLatex = '\\left. {%s} \\right/ {%s}'.format(num, denom);
        } else {
            rhsLatex = rhs.toLatex(syntax);
        }
        return [lhsLatex, rhsLatex];
    }
}

export class Lean_lll extends LeanArithmetic {
    static { this.register(); }

    get operator() {
        return '<<<';
    }
}

export class Lean_ggg extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 75;

    get operator() {
        return '>>>';
    }
}

export class LeanModular extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 70;

    get command() {
        return '\\%';
    }

    get operator() {
        return '%';
    }

    /** `%` is `HMod`, spelled `Mod` in the JSON fingerprint (not `Modular`). */
    get pathToken() {
        return 'Mod';
    }
}

export class LeanCons extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 67;
    static isRightAssociative = true;

    // Both :: and ::ᵥ are infixr:67. Accept another cons on the right.
    get stack_priority() {
        return LeanCons.input_priority - 1;
    }

    get command() {
        if (!this.subscript) return '::';
        const map = L.LeanToken.subscript;
        const inner = [...this.subscript]
            .map((ch) => (map[ch] !== undefined ? map[ch] : ch))
            .join('');
        return `::_${inner}`;
    }

    get operator() {
        return this.subscript ? `::${this.subscript}` : '::';
    }
}

export class LeanAppend extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 65;

    get command() {
        return '+\\!\\!+';
    }

    get operator() {
        return '++';
    }

    // Preserve ![x] literally. A coercion (x : Fin 1 → α) instead displays x
    // through the ordinary ascription renderer.
    static vectorRows(prefix, suffix) {
        const vector = suffix.peelParen();
        if (vector instanceof L.LeanNot && vector.isVectorLiteral &&
            !(vector.arg.arg instanceof L.LeanCaret || vector.arg.arg instanceof L.LeanArgsCommaSeparated))
            return [[prefix, suffix]];
        if (!(vector instanceof L.LeanParenthesis && vector.arg instanceof L.LeanColon)) return null;
        const type = vector.arg.rhs;
        if (!(type instanceof L.Lean_rightarrow) || type.rhs instanceof L.Lean_rightarrow) return null;
        const domain = type.lhs;
        if (domain instanceof L.LeanArgsSpaceSeparated && domain.args.length === 2 &&
            domain.args[0].text === 'Fin' && domain.args[1].text === '1')
            return [[prefix, suffix]];
        return null;
    }

    matrixLatexSpec() {
        return LeanAppend.vectorRows(this.lhs, this.rhs) ?? super.matrixLatexSpec();
    }

    latexFormat() {
        const rows = this.matrixLatexSpec();
        return rows ? LeanAppend.bmatrixFormat(rows.length, rows[0].length) : super.latexFormat();
    }

    latexArgs(syntax) {
        return this.matrixLatexArgs(syntax) ?? super.latexArgs(syntax);
    }

    static bmatrixFormat(nrows, ncols) {
        const row = Array(ncols).fill('%s').join(' & ');
        return '\\begin{bmatrix} ' + Array(nrows).fill(row).join(' \\\\ ') + ' \\end{bmatrix}';
    }
}

export class Lean_sqcup extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 68;

    get operator() {
        return '⊔';
    }

    /** `⊔` is `Sup`/`Max` (`max a b`); the JSON head is `Max`. */
    get pathToken() {
        return 'Max';
    }
}

export class Lean_sqcap extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 69;

    get operator() {
        return '⊓';
    }

    /** `⊓` is `Inf`/`Min` (`min a b`); the JSON head is `Min`. */
    get pathToken() {
        return 'Min';
    }
}

export class Lean_cdotp extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 72;

    get operator() {
        return this.subscript ? `⬝${this.subscript}` : '⬝';
    }

    get pathToken() {
        return this.subscript === 'ᵥ' ? 'DotProduct' : 'Dot';
    }

    get command() {
        const base = '{\\color{red}\\cdotp}';
        if (!this.subscript) return base;
        const map = L.LeanToken.subscript;
        const inner = [...this.subscript]
            .map((ch) => (map[ch] !== undefined ? map[ch] : ch))
            .join('');
        return `${base}_${inner}`;
    }

}

export class Lean_circ extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 90;

    /** `∘ₘ` — the subscript letter (e.g. the `ₘ` in subscript composition). */
    subscript = '';

    get operator() {
        return this.subscript ? `∘${this.subscript}` : '∘';
    }

    get command() {
        if (!this.subscript) return '\\circ';
        const map = L.LeanToken.subscript;
        const inner = [...this.subscript]
            .map((ch) => (map[ch] !== undefined ? map[ch] : ch))
            .join('');
        return `\\circ_{${inner}}`;
    }
}

export class Lean_blacktriangleright extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 75;

    get operator() {
        return '▸';
    }

    is_indented() {
        const p = this.parent;
        if (p instanceof L.LeanArgsNewLineSeparated) return true;
        // `LeanModule` subclasses `LeanStatements`; only non-module statement blocks get body indent.
        if (p instanceof L.LeanStatements && !(p instanceof L.LeanModule) && this.indent > 0) return true;
        return false;
    }
}

export class LeanUnaryArithmetic extends LeanUnary {
    static { this.register(); }

    get pathToken() {
        return jsonHead(this.func);
    }

    /** Keep the operator head instead of unwrapping: `x²` → `{Square: [x]}`. */
    toJSON(ctx = { leaves: new Map() }) {
        return { [this.pathToken]: [this.arg.toJSON(ctx)] };
    }
}

export class LeanUnaryArithmeticPost extends PostUnary(LeanUnaryArithmetic) {
    static { this.register(); }

    static input_priority = 72;

    get stack_priority() {
        return 60;
    }
    latexFormat() {
        return `{%s}${this.command}`;
    }
    latexArgs(syntax) {
        let arg = this.arg;
        // Parens around a self-delimiting expression (`|x|`,
        // `\sqrt{x}`, `{…}`) are redundant before a postfix operator (`²`, `³`, `!`, …).
        if (arg instanceof L.LeanParenthesis) {
            const inner = arg.arg;
            if (inner instanceof Lean_sqrt || inner instanceof L.LeanPairedGroup ||
                (inner instanceof L.LeanArgsSpaceSeparated && inner.is_Abs()))
                arg = inner;
        }
        return [arg.toLatex(syntax)];
    }

    replace(oldNode, newNode) {
        if (
            oldNode === this.arg &&
            newNode instanceof L.LeanArgsSpaceSeparated &&
            newNode.args[0] === oldNode
        ) {
            // Capture parent *before* constructing `app`: Args ctor reparents `this`.
            const parent = this.parent;
            if (!parent) throw new Error('LeanUnaryArithmeticPost.replace: no parent');
            // Keep operand under the postfix; lift juxtaposition above it.
            this.arg = oldNode;
            oldNode.parent = this;
            const app = new L.LeanArgsSpaceSeparated(
                [this, ...newNode.args.slice(1)],
                this.indent,
                this.level,
            );
            return parent.replace(this, app);
        }
        return super.replace(oldNode, newNode);
    }

    insert(caret, func, type) {
        if (this.arg === caret)
            return this.parent.insert(this, func, type);
        return super.insert(caret, func, type);
    }

    append($new, _func) {
        const {indent, level} = this;
        if (typeof $new === 'string') {
            const Ctor = L[$new];
            const caret = new L.LeanCaret(indent, level);
            const node = new Ctor(caret, indent, level);
            if (this.parent instanceof L.LeanArgsSpaceSeparated) {
                this.parent.push(node);
            } else {
                this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, node], indent, level));
            }
            return caret;
        }
        this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, $new], indent, level));
        return $new;
    }
}

export class LeanUnaryArithmeticPre extends LeanUnaryArithmetic {
    static { this.register(); }

    strFormat() {
        return `${this.operator}%s`;
    }
    latexFormat() {
        return `${this.command}{%s}`;
    }
}

/** Leading bar of `μ[|s]` (Mathlib `ProbabilityTheory.cond`); lives directly inside the `[…]`. */
export class LeanCondBar extends LeanUnaryArithmeticPre {
    static { this.register(); }

    static input_priority = 10;
    get stack_priority() {
        return 5;
    }
    get operator() {
        return '|';
    }
    get command() {
        return '\\mid ';
    }
}

/** Unary minus. */
export class LeanNeg extends LeanUnaryArithmeticPre {
    static { this.register(); }

    static input_priority = 75;
    get operator() {
        return '-';
    }
    get command() {
        return '-';
    }

    sep() {
        return this.arg instanceof LeanNeg ? ' ' : '';
    }
    strFormat() {
        return `${this.operator}${this.sep()}%s`;
    }
    latexArgs(syntax) {
        let arg = this.arg;
        if (arg instanceof L.LeanParenthesis) {
            if (
                arg.arg instanceof LeanDiv ||
                (arg.arg instanceof LeanMul && !arg.arg.command)
            )
                arg = arg.arg;
        }
        return [arg.toLatex(syntax)];
    }
}

/** Unary plus. */
export class LeanPlus extends LeanUnaryArithmeticPre {
    static { this.register(); }

    get operator() {
        return '+';
    }
    get command() {
        return '+';
    }
}

/** Mathlib `postfix:1024 "ˣ"` (`αˣ` = `Units α`). A space is not the notation. */
export class LeanUnits extends LeanUnaryArithmeticPost {
    static { this.register(); }

    static input_priority = 1024;
    get operator() {
        return 'ˣ';
    }
    get command() {
        return '^\\times';
    }
}

/** Postfix complement `ᶜ` (`Bᶜ`). Mathlib `postfix:1024 "ᶜ" => compl`. */
export class LeanCompl extends LeanUnaryArithmeticPost {
    static { this.register(); }

    static input_priority = 1024;
    get operator() {
        return 'ᶜ';
    }
    get command() {
        return '^{c}';
    }
}

/** Postfix inverse `⁻¹`. Lean `postfix:max` (tighter than `^`). */
export class LeanInv extends LeanUnaryArithmeticPost {
    static { this.register(); }

    static input_priority = 1024;
    get operator() {
        return '⁻¹';
    }
    get command() {
        return '^{-1}';
    }
    latexArgs(syntax) {
        return [this.arg.peelLatexCoe().toLatex(syntax)];
    }

}

/** Mathlib `infixl:80 " ⁻¹' "` — preimage `f ⁻¹' s`. */
export class LeanPreimage extends LeanArithmetic {
    static { this.register(); }

    static input_priority = 80;
    get operator() {
        return "⁻¹'";
    }
    get command() {
        return "^{-1'}";
    }
    latexFormat() {
        return "{%s}^{-1'}\\,{%s}";
    }
    latexArgs(syntax) {
        let lhs = this.lhs.peelLatexCoe();
        let rhs = this.rhs.peelLatexCoe();
        // juxtaposed lhs needs parens or it reads as `s (t ^{-1'} A)`
        if (lhs instanceof L.LeanArgsSpaceSeparated)
            return [`\\left(${lhs.toLatex(syntax)}\\right)`, rhs.toLatex(syntax)];
        return [lhs.toLatex(syntax), rhs.toLatex(syntax)];
    }
}

/** Postfix factorial `n !`. */
export class LeanFactorial extends LeanUnaryArithmeticPost {
    static { this.register(); }

    static input_priority = 10000;
    get operator() {
        return '!';
    }
    get command() {
        return '!';
    }
    strFormat() {
        return '%s !';
    }
    // Visible space before `!` (KaTeX collapses source whitespace in math mode).
    latexFormat() {
        return '{%s}\\ {!}';
    }
}

/** Postfix positive part `⁺`. */
export class LeanPosPart extends LeanUnaryArithmeticPost {
    static { this.register(); }

    static input_priority = 71;
    get operator() {
        return '⁺';
    }
    get command() {
        return '^{+}';
    }
}

/** Postfix negative part `⁻`. */
export class LeanNegPart extends LeanUnaryArithmeticPost {
    static { this.register(); }

    static input_priority = 71;
    get operator() {
        return '⁻';
    }
    get command() {
        return '^{-}';
    }
}

/** Square root `√`. */
export class Lean_sqrt extends LeanUnaryArithmeticPre {
    static { this.register(); }

    static input_priority = 72;
    get stack_priority() {
        return 71;
    }
    get operator() {
        return '√';
    }

    latexArgs(syntax) {
        let arg = this.arg.peelLatexCoe();
        if (arg instanceof L.LeanParenthesis) arg = arg.arg;
        return [arg.toLatex(syntax)];
    }

}

/** Prefix conjugate `~z` (`starRingEnd ℂ`). */
export class LeanConj extends LeanUnaryArithmeticPre {
    static { this.register(); }

    static input_priority = 1024;
    get operator() {
        return '~';
    }
    get command() {
        return '\\overline';
    }
}

/** Postfix square `²`. */
export class LeanSquare extends LeanUnaryArithmeticPost {
    static { this.register(); }

    /** `notation:max x "²"` (Notation/Algebra/Power.lean): binds tighter than `*`. */
    static input_priority = 1024;

    get operator() {
        return '²';
    }
    get command() {
        return '^2';
    }
}

/** Cube root `∛`. */
export class LeanCubicRoot extends LeanUnaryArithmeticPre {
    static { this.register(); }

    get stack_priority() {
        return 71;
    }
    get operator() {
        return '∛';
    }
    get command() {
        return '\\sqrt[3]';
    }
    latexArgs(syntax) {
        let arg = this.arg;
        if (arg instanceof L.LeanParenthesis) arg = arg.arg;
        return [arg.toLatex(syntax)];
    }
}

/** Up arrow `↑`. */
export class Lean_uparrow extends LeanUnaryArithmeticPre {
    static { this.register(); }

    static input_priority = 1024;
    get stack_priority() {
        return 70;
    }
    get operator() {
        return '↑';
    }
    /** Erased cast: `↑r` has the same fingerprint as `r`. */
    toJSON(ctx = { leaves: new Map() }) {
        return this.arg.toJSON(ctx);
    }
    peelLatexCoe() {
        return this.arg.peelLatexCoe();
    }
}

/** Double up arrow `⇑`. */
export class LeanUparrow extends LeanUnaryArithmeticPre {
    static { this.register(); }

    static input_priority = 1024;
    get stack_priority() {
        return 71;
    }
    get operator() {
        return '⇑';
    }
    /** Erased cast: `⇑r` has the same fingerprint as `r`. */
    toJSON(ctx = { leaves: new Map() }) {
        return this.arg.toJSON(ctx);
    }
}

/** Postfix cube `³`. */
export class LeanCube extends LeanUnaryArithmeticPost {
    static { this.register(); }

    /** Lean `postfix:max`: binds tighter than any binary (`a * b³` = `a * (b³)`). */
    static input_priority = 1024;

    get operator() {
        return '³';
    }
    get command() {
        return '^3';
    }
}

/** Quartic root `∜`. */
export class LeanQuarticRoot extends LeanUnaryArithmeticPre {
    static { this.register(); }

    get stack_priority() {
        return 71;
    }
    get operator() {
        return '∜';
    }
    get command() {
        return '\\sqrt[4]';
    }
    latexArgs(syntax) {
        let arg = this.arg;
        if (arg instanceof L.LeanParenthesis) arg = arg.arg;
        return [arg.toLatex(syntax)];
    }
}

/** Postfix fourth power `⁴`. */
export class LeanTesseract extends LeanUnaryArithmeticPost {
    static { this.register(); }

    /** Lean `postfix:max`. */
    static input_priority = 1024;

    get operator() {
        return '⁴';
    }
    get command() {
        return '^4';
    }
}

/** Postfix transpose `ᵀ`. */
export class LeanTranspose extends LeanUnaryArithmeticPost {
    static { this.register(); }

    /** Mathlib `postfix:1024 "ᵀ"` — `u ⬝ᵥ Vᵀ` is `u ⬝ᵥ (Vᵀ)`, not `(u ⬝ᵥ V)ᵀ`. */
    static input_priority = 1024;

    /** The LaTeX renders `ᵀ` as `T`, so the JSON head matches the visible notation. */
    get pathToken() {
        return 'T';
    }

    get operator() {
        return 'ᵀ';
    }
    get command() {
        return '^{\\color{magenta} T}';
    }

    latexArgs(syntax) {
        // `(H)ᵀ` and `(H : T)ᵀ` are the atom `Hᵀ`. The source pair only groups
        // the ascription; once the type is elided, the parentheses are redundant.
        let base = this.arg;
        while (base instanceof L.LeanParenthesis) {
            if (base.isLatexArgAscription()) {
                base = L.LeanParenthesis.peelNestedTermAscription(base.latexContentArg().lhs);
                continue;
            }
            base = base.latexContentArg();
        }
        // A dotted field retains its own receiver grouping. Methods rendered
        // as prefix functions still need parentheses around the whole result.
        if (base instanceof L.LeanToken || base instanceof L.LeanGet ||
            base instanceof L.LeanGetElemQuote || base instanceof L.LeanGetElemQue ||
            (base instanceof L.LeanProperty && base.latexFormat() === base.dottedLatexFormat) ||
            base.matrixLatexSpec())
            return [base.toLatex(syntax)];
        const latex = this.arg.toLatex(syntax);
        // Keep one visible pair around compound operands.
        if (this.arg instanceof L.LeanParenthesis && this.arg.isLatexStretchy())
            return [latex];
        return [`\\left(${latex}\\right)`];
    }
}

/** Postfix hermitian adjoint / conjTranspose `ᴴ`. */
export class LeanAdjoint extends LeanUnaryArithmeticPost {
    static { this.register(); }

    /** Mathlib `postfix:1024 "ᴴ"`. */
    static input_priority = 1024;

    get operator() {
        return 'ᴴ';
    }
    get command() {
        return '^{\\color{magenta} {\\dagger}}';
    }
}

/** Pipeline `|>`. */
export class LeanPipeForward extends LeanUnaryArithmeticPost {
    static { this.register(); }

    get operator() {
        return '|>';
    }
    strFormat() {
        return `%s ${this.operator}`;
    }
}
