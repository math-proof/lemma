/**
 * Indexing: `LeanGet`, `LeanGetWhiteSquareBracket`, `LeanGetElemQue`,
 * `LeanGetElemQuote`.
 *
 * The `LeanGetElemBase` / `LeanGetElemBaseBinary` mixins live in `utility.js`.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { LeanGetElemBase, LeanGetElemBaseBinary } from './utility.js';
import { LeanArgs, LeanBinary } from './abstract.js';
import { Lean } from './base.js';

const L = Lean.classes;

export class LeanGet extends LeanGetElemBaseBinary(LeanBinary) {
    static { this.register(); }

    static input_priority = 67;

    /**
     * A colon index is a slice (or typed binder), not an ordinary coordinate.
     * It ends the flattenable part of a Get chain: `X[a:b][c]` applies `[c]`
     * to the sliced vector, unlike the multi-index `X[a:b, c]`.
     */
    static isSliceIndex(index) {
        if (index instanceof L.LeanColon) return true;
        if (index instanceof L.LeanParenthesis) return LeanGet.isSliceIndex(index.arg);
        if (index instanceof L.LeanArgsCommaSeparated) {
            return index.args.some((arg) => LeanGet.isSliceIndex(arg));
        }
        return false;
    }

    /**
     * Unwrap grouping parentheses around an explicit-bounds access
     * `(z[i]'proof)`, which is `LeanParenthesis[LeanGetElemQuote]`, so an
     * outer Get can continue the same index chain.
     */
    static getElemQuoteOf(node) {
        while (node instanceof L.LeanParenthesis) node = node.arg;
        return node instanceof L.LeanGetElemQuote ? node : null;
    }

    collectGetElemChain({ sliceBoundary = false } = {}) {
        return LeanGet.collectGetElemChain(this, { sliceBoundary });
    }

    static collectGetElemChain(root, { sliceBoundary = false } = {}) {
        const indices = [];
        let node = root;
        for (;;) {
            if (node instanceof LeanGet) {
                // Keep the Get node carrying the slice as `base`, so the outer
                // indices render as a second subscript on the sliced expression.
                // `toJSON` uses the same boundary for its fingerprint. Other parser
                // decisions keep the historical whole-chain collection.
                if (sliceBoundary && node !== root && LeanGet.isSliceIndex(node.rhs)) break;
                indices.unshift(node.rhs);
                node = node.lhs;
                continue;
            }
            const quote = LeanGet.getElemQuoteOf(node);
            if (!quote) break;
            if (sliceBoundary && node !== root && LeanGet.isSliceIndex(quote.args[1])) break;
            indices.unshift(quote.args[1]);
            node = quote.args[0];
        }
        return {base: node, indices};
    }

    /**
     * A slice starts a new rendering segment even though its node is still the
     * `lhs` of the outer Get. Such a boundary node owns its own subscript; an
     * ordinary inner `R[i]` leaves all indices to the outermost node.
     */
    static isLatexChainRoot(node) {
        const parent = node.parent;
        if (!(parent instanceof LeanGet) && !(parent instanceof L.LeanGetElemQuote)) return true;
        return LeanGet.collectGetElemChain(parent, { sliceBoundary: true }).base === node;
    }

    isLatexChainRoot() {
        return LeanGet.isLatexChainRoot(this);
    }

    /**
     * `max[y : T] f y` / `min[…]` / `sup[…]` / `inf[…]` — a big operator whose bound
     * variable is drawn under the operator, not as a subscript.
     * @returns {string | null} the LaTeX command (`\\max`, …)
     */
    static limitsOperator(base, indices) {
        if (!(base instanceof L.LeanToken) || indices.length !== 1) return null;
        if (['max', 'min', 'sup', 'inf'].includes(base.text)) return `\\${base.text}`;
        // Sentinels for argmax / argmin — see `latexFormat` (must not use `\limits` on `^{-1}`).
        if (base.text === 'max⁻¹') return 'argmax';
        if (base.text === 'min⁻¹') return 'argmin';
        return null;
    }

    static expectBinderIndexLatex(ix, syntax) {
        if (ix instanceof L.LeanColon) {
            let ty = ix.rhs;
            if (ty instanceof L.LeanParenthesis) ty = ty.arg;
            if (ty instanceof L.LeanCond) {
                return `{${ix.lhs.toLatex(syntax)}} : {${ty.lhs.toLatex(syntax)}}`;
            }
        }
        return ix.toLatex(syntax);
    }

    // A quoted TeX symbol can carry both scripts on the same nucleus.
    // Leave compound bases and identifiers with an existing subscript grouped.
    static quotedSuperscript(base) {
        if (base instanceof L.LeanParenthesis && base.isLatexArgAscription())
            base = L.LeanParenthesis.peelNestedTermAscription(base.latexContentArg().lhs);
        if (!(base instanceof L.LeanDoubleAngleQuotation && base.arg instanceof L.LeanToken))
            return null;
        const { text } = base.arg;
        return /^(?:\p{L}|\\[A-Za-z]+)\^(?:\{[^{}]+\}|[\p{L}\d])$/u.test(text) ? text : null;
    }

    static chainLatexArgs(root, syntax) {
        // Nested segment of a longer chain: outer node owns multi-index LaTeX.
        if (!LeanGet.isLatexChainRoot(root))
            return [root.args[0].toLatex(syntax), root.args[1].toLatex(syntax)];

        const {base, indices} = LeanGet.collectGetElemChain(root, { sliceBoundary: true });
        if (base instanceof L.LeanToken && base.text === '𝔼') {
            return [
                base.toLatex(syntax),
                ...indices.map((ix) => LeanGet.expectBinderIndexLatex(ix, syntax)),
            ];
        }
        if (LeanGet.limitsOperator(base, indices))
            return [LeanGet.expectBinderIndexLatex(indices[0], syntax)];
        if (indices.length === 1 && indices[0] instanceof L.LeanCondBar)
            return [base.toLatex(syntax), indices[0].arg.toLatex(syntax)];
        const condExp = indices.length === 1 ? LeanGet.condExpLatex(indices[0], syntax) : null;
        if (condExp) return [base.toLatex(syntax), ...condExp];
        const indexParts = indices.map((ix) => ix.toLatex(syntax));
        const symbol = LeanGet.quotedSuperscript(base);
        if (symbol) {
            const index = indexParts.join(', ');
            return [symbol, /^[A-Za-z0-9]$/.test(index) ? index : '{' + index + '}'];
        }

        if (base instanceof L.LeanProperty && base.rhs instanceof L.LeanToken) {
            const fmt = base.latexFormat();
            const args = base.latexArgs(syntax);
            if (args.length && fmt.includes('%s')) return [...args, ...indexParts];
        }

        if (indices.length >= 2) return [base.toLatex(syntax), ...indexParts];

        const spec = root.propertyGetElemLatex(syntax, indices[0].toLatex(syntax));
        if (spec) return spec.args;
        return [root.args[0].toLatex(syntax), indices[0].toLatex(syntax)];
    }

    latexArgs(syntax) {
        return LeanGet.chainLatexArgs(this, syntax);
    }

    /**
     * `μ[f | m]` — Mathlib conditional expectation `condExp m μ f`. The `|` may sit inside a
     * lambda body (`μ[fun ω => f ω | ℱ n]`), since `fun` extends as far as possible.
     * @returns {[string, string] | null} LaTeX of `f` and `m`
     */
    static condExpLatex(ix, syntax) {
        if (ix instanceof L.LeanCond) return [ix.lhs.toLatex(syntax), ix.rhs.toLatex(syntax)];
        if (ix instanceof L.LeanFun && ix.arg instanceof L.LeanBinary && ix.arg.rhs instanceof L.LeanCond) {
            const arrow = ix.arg;
            const bar = arrow.rhs;
            const saved = arrow.args[1];
            arrow.args[1] = bar.lhs;
            let fn;
            try {
                fn = ix.toLatex(syntax);
            } finally {
                arrow.args[1] = saved;
            }
            return [fn, bar.rhs.toLatex(syntax)];
        }
        return null;
    }

    static chainLatexFormat(root) {
        if (!LeanGet.isLatexChainRoot(root)) return '{%s}_{%s}';

        const {base, indices} = LeanGet.collectGetElemChain(root, { sliceBoundary: true });
        // `μ[|s]` — conditional measure `cond μ s`
        const limitsOp = LeanGet.limitsOperator(base, indices);
        // `\foo^{-1}\limits_{i}` / `\mathop{\foo^{-1}}\limits_{i}` promote `^{-1}` to an
        // *overscript*. Keep `^{-1}` as a side superscript and put the binder under:
        if (limitsOp === 'argmax') return '\\underset{%s}{\\operatorname{max}^{-1}}';
        if (limitsOp === 'argmin') return '\\underset{%s}{\\operatorname{min}^{-1}}';
        if (limitsOp) return `${limitsOp}\\limits_{%s}`;
        if (indices.length === 1 && indices[0] instanceof L.LeanCondBar)
            // Lean `μ[|s]` has an empty slot before `|`; do not invent a · placeholder.
            return '{%s}\\left[\\,\\middle|\\, {%s}\\right]';
        // Mathlib `μ[f | m]` (`condExp`), base is the measure — not Expect-sugar `𝔼[…](…)`.
        // Keep the measure as the left operand; do not wrap in `\mathbb{E}`.
        if (indices.length === 1 && !(base instanceof L.LeanToken && base.text === '𝔼') &&
            (indices[0] instanceof L.LeanCond ||
                (indices[0] instanceof L.LeanFun && indices[0].arg instanceof L.LeanBinary && indices[0].arg.rhs instanceof L.LeanCond)))
            return '{%s}\\left[{%s} \\,\\middle|\\, {%s}\\right]';
        if (base instanceof L.LeanProperty && base.rhs instanceof L.LeanToken) {
            const fmt = base.latexFormat();
            if (fmt.includes('%s')) {
                const indexFmt = indices.map(() => '%s').join(', ');
                if (base.isElementwiseExp) return `${fmt}_{${indexFmt}}`;
                return `{\\left(${fmt}\\right)}_{${indexFmt}}`;
            }
        }
        if (base instanceof L.LeanToken && base.text === '𝔼') {
            if (indices.length >= 2)
                return `\\mathop{{%s}}\\limits_{${indices.map(() => '%s').join(', ')}}`;
            return '\\mathop{{%s}}\\limits_{%s}';
        }
        if (LeanGet.quotedSuperscript(base)) return '%s_%s';
        if (indices.length >= 2) {
            return `{%s}_{${indices.map(() => '%s').join(', ')}}`;
        }

        const spec = root.propertyGetElemLatex(null, '');
        if (spec) return spec.format;
        return '{%s}_{%s}';
    }

    latexFormat() {
        return LeanGet.chainLatexFormat(this);
    }

    strFormat() {
        return '%s[%s]';
    }

    /**
     * Path fingerprint normalization: `R[i][j]`, `R[i, j]`, and explicit-bounds
     * equivalents are the same two-dimensional access. Emit `Get(R, i, j)`
     * for all of them, flattening the cascaded chain and comma index groups.
     * A parenthesized tuple remains one index because its node is not a
     * comma-separated group; slices stay boundaries.
     */
    static getElemJSON(root, ctx = { leaves: new Map() }) {
        const {base, indices} = LeanGet.collectGetElemChain(root, {sliceBoundary: true});
        const expanded = indices.flatMap((index) =>
            index instanceof L.LeanArgsCommaSeparated
                ? index.args
                : [index]);
        return {
            Get: [base.toJSON(ctx), ...expanded.map((index) => index.toJSON(ctx))],
        };
    }

    toJSON(ctx = { leaves: new Map() }) {
        return LeanGet.getElemJSON(this, ctx);
    }
}

/** `P⟦s | m⟧` — Mathlib `ProbabilityTheory` conditional notation; glued like `GetElem`. */
export class LeanGetWhiteSquareBracket extends LeanGetElemBaseBinary(LeanBinary) {
    static { this.register(); }

    static input_priority = 67;

    latexFormat() {
        return '{%s}\\left\\llbracket {%s} \\right\\rrbracket';
    }

    strFormat() {
        return '%s⟦%s⟧';
    }

    push_right(funcName) {
        if (funcName === 'LeanWhiteSquareBracket') return this;
        return super.push_right(funcName);
    }
}

export class LeanGetElemQue extends LeanGetElemBaseBinary(LeanBinary) {
    static { this.register(); }

    static input_priority = 67;

    latexArgs(syntax) {
        const spec = this.propertyGetElemLatex(syntax, `${this.rhs.toLatex(syntax)}?`);
        if (spec) return spec.args;
        return super.latexArgs(syntax);
    }

    latexFormat() {
        const spec = this.propertyGetElemLatex(null, '');
        if (spec) return spec.format;
        return '{%s}_{%s?}';
    }

    strFormat() {
        return '%s[%s]?';
    }
}

export class LeanGetElemQuote extends LeanGetElemBase(LeanArgs) {
    static { this.register(); }

    static input_priority = 67;

    /**
     * `v[i]'(proof)` is the explicit-bounds variant of `v[i]`: the third argument
     * only proves `i` is in range. LaTeX shows the same subscript as `v[i]` and
     * omits that proof, which would otherwise print as `v_{i'\ (by grind)}`.
     * Cascaded chains share the outer subscript exactly as `LeanGet` does.
     */
    collectGetElemChain({ sliceBoundary = false } = {}) {
        return LeanGet.collectGetElemChain(this, { sliceBoundary });
    }

    latexArgs(syntax) {
        return LeanGet.chainLatexArgs(this, syntax);
    }

    latexFormat() {
        return LeanGet.chainLatexFormat(this);
    }

    strFormat() {
        return "%s[%s]'%s";
    }

    /**
     * `v[i]'(proof)` fingerprints as the ordinary access `v[i]`: the range proof
     * is an implementation detail, so `args[2]` is omitted and cascaded accesses
     * share `LeanGet`'s flattening.
     */
    toJSON(ctx = { leaves: new Map() }) {
        return LeanGet.getElemJSON(this, ctx);
    }
}
