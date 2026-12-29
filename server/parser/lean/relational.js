/**
 * Relational comparisons: `LeanRelational` and `>` / `<` / `≥` / `≤` / `=` /
 * `==` / `!=` / `≠` / `≡` / `≢` / `≃` / `≈` / `≍` / `＝` / `∣` / `⟂` / `∼[π]`, plus JS `≪` / `≫`.
 *
 * `LeanFilterRelational` stays in this module (only `≥` / `≤` use it).
 * `Lean_ll` and `Lean_gg` stay in the arithmetic module: there they extend
 * `LeanArithmetic`, not `LeanRelational`.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { escapeSpecialsForLatex } from './utility.js';
import { LeanBinaryBoolean } from './boolean.js';
import { Lean } from './base.js';

const L = Lean.classes;

export class LeanRelational extends LeanBinaryBoolean {
    static { this.register(); }

    static input_priority = 50;

    insert_tactic(caret, token) {
        return this.insert_word(caret, token);
    }

    /**
     * `lhs =\n  rhs` while the caret indent drifted inside parentheses
     * (`𝔼(\n  (…\n    ∇ …) =\n  ∫ …`). The next line is still the right-hand side
     * when it stays deeper than the enclosing `have` / `let` / tactic.
     */
    insert_newline(caret, newline_count, indent, next) {
        if (caret === this.rhs && caret instanceof L.LeanCaret && indent >= this.indent) {
            caret.indent = indent;
            return caret;
        }
        if (caret === this.rhs && caret instanceof L.LeanCaret && this.rhsContinues(indent, next)) {
            caret.indent = indent;
            const nl = new L.LeanArgsNewLineSeparated([caret], indent, caret.level);
            this.rhs = nl;
            return newline_count > 1 ? nl.push_newlines(newline_count - 1) : caret;
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    /**
     * The next line is still the right-hand side when it stays deeper than the
     * enclosing `have` / `let` / tactic, or deeper than the declaration whose
     * type contains this equation (`lemma … :\n  ∑ … =\n    rhs := by`).
     * `:=` / `where` close the type instead.
     * @param {number} indent
     * @param {string} [next]
     */
    rhsContinues(indent, next) {
        if (next === ':=' || next === 'where' || next === '|') return false;
        let p = this.parent;
        while (p) {
            if (
                p instanceof L.LeanHave || p instanceof L.LeanLet || p instanceof L.LeanTactic ||
                p instanceof L.LeanColon || p instanceof L.LeanLemma ||
                p instanceof L.LeanTheorem || p instanceof L.LeanDef
            )
                return indent > p.indent;
            p = p.parent;
        }
        return false;
    }

    sep() {
        if (this.rhs instanceof L.LeanArgsNewLineSeparated || this.rhs instanceof L.LeanStatements)
            return '\n';
        const rhsLine = this.rhs?.line;
        if (typeof this.opLeadIndent === 'number') {
            if (typeof rhsLine === 'number' && typeof this._birthLine === 'number' && rhsLine > this._birthLine)
                return '\n';
            return ' ';
        }
        const lhsEnd = Lean.lastSourceLine(this.lhs);
        if (lhsEnd >= 0 && typeof rhsLine === 'number' && rhsLine > lhsEnd) return '\n';
        return ' ';
    }

    latexArgs(syntax = null) {
        const [lhs, rhs] = this.strip_parenthesis();
        return [lhs.toLatex(syntax), rhs.toLatex(syntax)];
    }

}

/** Relational / equality binary nodes (`>`, `≥`, `=`, `≃`, `∣`, …). */
export class Lean_gt extends LeanRelational {
    static { this.register(); }

    get operator() {
        return '>';
    }

}
/**
 * `≤ᵐ[μ]` / `≥ᶠ[l]` — relation with an optional `ᵐ`/`ᶠ` superscript and bracketed measure/filter.
 * @template {typeof LeanRelational} T
 * @param {T} Base
 */
function LeanFilterRelational(Base) {
    return class extends Base {
        superscript = '';
        modifier = '';

        opStr() {
            let op = this.operator + (this.superscript || '');
            if (this.modifier) op += `[${this.modifier}]`;
            return op;
        }

        /** Like `LeanEq.opLatex`: the ambient measure of `ᵐ` is elided, a filter `ᶠ[l]` is shown. */
        opLatex() {
            let op = this.command;
            if (this.superscript) {
                const map = L.LeanToken.supscript;
                op += `^{${[...this.superscript].map((ch) => (map[ch] !== undefined ? map[ch] : ch)).join('')}}`;
                if (this.superscript === 'ᶠ' && this.modifier)
                    op += `_{${escapeSpecialsForLatex(this.modifier.trim())}}`;
            }
            return op;
        }

        strFormat() {
            if (!this.superscript) return super.strFormat();
            return this.opJoin(this.opStr());
        }

        latexFormat() {
            if (!this.superscript) return super.latexFormat();
            return `{%s} ${this.opLatex()}${this.sep()}{%s}`;
        }
    };
}

export class Lean_ge extends LeanFilterRelational(LeanRelational) {
    static { this.register(); }

    isAscii = false;

    get operator() {
        return '≥';
    }

}
export class Lean_lt extends LeanRelational {
    static { this.register(); }

    get operator() {
        return '<';
    }

}
export class Lean_le extends LeanFilterRelational(LeanRelational) {
    static { this.register(); }

    // Source spelling, independent of the normalized operator used for printing.
    isAscii = false;

    get operator() {
        if (this.parent instanceof L.LeanColon && this.parent.parent?.parent instanceof L.LeanElabRules)
            return '<=';
        return '≤';
    }

}

export class LeanEq extends LeanRelational {
    static { this.register(); }

    /** @type {string} unicode superscript glyph(s), e.g. `ᵐ` */
    superscript = '';
    /** @type {string} bracketed measure, e.g. `ν` — required by Lean notation, elided in LaTeX */
    modifier = '';

    get command() {
        return '=';
    }

    get operator() {
        return '=';
    }

    /** Echo operator: `=` + superscript + optional `[modifier]`. */
    opStr() {
        let op = this.operator + (this.superscript || '');
        if (this.modifier) op += `[${this.modifier}]`;
        return op;
    }

    /** LaTeX operator: `=` + mapped superscript; measure bracket omitted. */
    opLatex() {
        let op = this.command;
        if (this.superscript) {
            const map = L.LeanToken.supscript;
            const inner = [...this.superscript]
                .map((ch) => (map[ch] !== undefined ? map[ch] : ch))
                .join('');
            op += `^{${inner}}`;
        }
        // `=ᶠ[l]` — the filter is not implied by context (unlike the ambient measure of `=ᵐ[μ]`)
        if (this.superscript === 'ᶠ' && this.modifier)
            op += `_{${escapeSpecialsForLatex(this.modifier.trim())}}`;
        return op;
    }

    latexArgs(syntax) {
        if (syntax) syntax[this.opStr().split('[')[0]] = true;
        return super.latexArgs(syntax);
    }

    strFormat() {
        return this.opJoin(this.opStr());
    }

    latexFormat() {
        const sep = this.sep();
        return `{%s} ${this.opLatex()}${sep}{%s}`;
    }

    /**
     * Inside a `ℙ[…]` event an equality is the observed value, so only its
     * right-hand side is fingerprinted: `ℙ[π](x[0] = «\sf{x}»[0] | …)` keeps
     * `«\sf{x}»[0]` and drops `x[0] =`.
     * @returns {boolean}
     */
    inProbEvent() {
        for (let p = this.parent; p; p = p.parent)
            if (p instanceof L.LeanProb) return true;
        return false;
    }

    /** @param {{leaves: Map<string, number>, binders?: string[], syntaxFingerprint?: boolean}} [ctx] */
    toJSON(ctx = { leaves: new Map() }) {
        // Syntax paths distinguish an explicit equality from a bare observation.
        if (ctx.syntaxFingerprint !== true && this.inProbEvent()) return this.rhs.toJSON(ctx);
        // Almost-everywhere equality `=ᵐ[μ]`. The measure is not a JSON child.
        if (this.superscript === 'ᵐ')
            return { MEq: [this.lhs.toJSON(ctx), this.rhs.toJSON(ctx)] };
        return super.toJSON(ctx);
    }

}

/**
 * `x ⟂ᵢ[π] y` / `x ⟂ᵢ[π] (y, z)` — independence (`\perp` from the class name).
 * Optional unicode `subscript` (e.g. `ᵢ`) and bracketed `modifier` measure (echo only).
 * Conditional form `x ⟂ᵢ[π] y | z` is `(x ⟂ᵢ[π] y) | z` via `LeanCond` (priority 33).
 */
export class Lean_perp extends LeanRelational {
    static { this.register(); }

    /** @type {string} unicode subscript glyph(s), e.g. `ᵢ` */
    subscript = '';
    /** @type {string} bracketed measure, e.g. `π` / `𝕡` — required by Lean notation, elided in LaTeX */
    modifier = '';

    get operator() {
        return '⟂';
    }

    get pathToken() {
        return "Indep";
    }

    /** Echo operator: `⟂` + subscript + optional `[modifier]`. */
    opStr() {
        let op = this.operator + (this.subscript || '');
        if (this.modifier) op += `[${this.modifier}]`;
        return op;
    }

    /** LaTeX operator: `\perp` + `_{i}` from subscript; measure bracket omitted. */
    opLatex() {
        let op = this.command; // `\perp` via Lean_* naming
        if (this.subscript) {
            const map = L.LeanToken.subscript;
            const inner = [...this.subscript]
                .map((ch) => (map[ch] !== undefined ? map[ch] : ch))
                .join('');
            op += `_{${inner}}`;
        }
        return op;
    }

    /** `⟂ᵢ` is (conditional) independence: both operands are random variables. */
    get isIndependence() {
        return this.subscript === 'ᵢ';
    }

    /**
     * The `⟂ᵢ` node a CondIndep `| Z` attaches to: `n` itself, or the only line of a one-line
     * block (a `∀ …,` body starting on a new line parses as `LeanArgsNewLineSeparated[⟂ᵢ]`).
     * @returns {Lean_perp | null}
     */
    static independenceOf(n) {
        while (n instanceof L.LeanArgsNewLineSeparated && n.args.length === 1) n = n.args[0];
        return n instanceof Lean_perp && n.isIndependence ? n : null;
    }

    /**
     * Colour a random-variable operand of `⟂ᵢ` red, head only (`Lean.headTokens`): `r[t + 1:]` → `r`,
     * `(s t, a t)` → `s`, `a`; indices and arguments stay black. Red wins over an enclosing ℙ/𝔼's
     * magenta: inside `⟂ᵢ` the term is a random variable, not a random argument. `neverRed`
     * (big-operator indices) is respected at render time.
     */
    static markRandomVariableTerm(x) {
        for (const h of Lean.headTokens(x)) {
            h.kwargs.isRandomVariable = true;
            delete h.kwargs.isRandomArgument;
        }
    }

    latexArgs(syntax) {
        if (syntax) syntax['⟂'] = true;
        if (this.isIndependence) for (const a of this.args) Lean_perp.markRandomVariableTerm(a);
        // keep a parenthesized pair rhs `(y, z)` intact — it is an argument, not grouping
        return this.args.map((a) => a.toLatex(syntax));
    }

    strFormat() {
        return this.opJoin(this.opStr());
    }

    latexFormat() {
        const sep = this.sep();
        return `{%s} ${this.opLatex()}${sep}{%s}`;
    }
}

/**
 * `x ∼[π] μ` — density-free HasLaw / Distributed (`HasLaw x μ π`).
 * Bracketed measure `modifier` is required by the Lean notation and echoed;
 * elided in LaTeX (same convention as `⟂ᵢ[π]`). LHS is the random variable
 * (red); RHS is a law / measure (e.g. `gaussianReal μ σ`), not marked as an RV.
 */
export class LeanDistributed extends LeanRelational {
    static { this.register(); }

    /** @type {string} bracketed measure, e.g. `π` — required by Lean notation, elided in LaTeX */
    modifier = '';

    get operator() {
        return '∼';
    }

    get command() {
        return '\\sim';
    }

    /** Echo operator: `∼` + `[modifier]`. */
    opStr() {
        let op = this.operator;
        if (this.modifier) op += `[${this.modifier}]`;
        return op;
    }

    /** LaTeX operator: `\sim`; measure bracket omitted. */
    opLatex() {
        return this.command;
    }

    latexArgs(syntax) {
        if (syntax) syntax['∼'] = true;
        // only the RV (lhs) is red; the law/measure on the rhs stays unmarked
        Lean_perp.markRandomVariableTerm(this.args[0]);
        return this.args.map((a) => a.toLatex(syntax));
    }

    strFormat() {
        return this.opJoin(this.opStr());
    }

    latexFormat() {
        const sep = this.sep();
        return `{%s} ${this.opLatex()}${sep}{%s}`;
    }
}

export class LeanBEq extends LeanRelational {
    static { this.register(); }

    get command() {
        return '\\!\\!=';
    }

    get operator() {
        return '==';
    }
}
export class LeanBNe extends LeanRelational {
    static { this.register(); }

    isAscii = true;

    // Keep the existing fingerprint spelling independent of the class name.
    get func() { return 'bne'; }

    get command() {
        return '!=';
    }

    get operator() {
        return '!=';
    }
}
export class Lean_ne extends LeanRelational {
    static { this.register(); }

    // Propositional inequality has no ASCII alias. `!=` is Boolean LeanBNe.
    isAscii = false;

    get operator() {
        return '≠';
    }

}
export class Lean_equiv extends LeanRelational {
    static { this.register(); }

    static input_priority = 32;

    get operator() {
        return '≡';
    }

    get pathToken() {
        return "Iff";
    }
}
export class LeanNotEquiv extends LeanRelational {
    static { this.register(); }

    static input_priority = 32;

    get command() {
        return '\\not\\equiv';
    }

    get operator() {
        return '≢';
    }

    get pathToken() {
        return "NotIff";
    }
}
export class Lean_simeq extends LeanRelational {
    static { this.register(); }

    static input_priority = 50;

    /** @type {string | null} unicode superscript glyph, e.g. `ᵐ` (measurable equivalence) */
    superscript = null;
    /** @type {string} right-script suffix, e.g. `L` / `ₐ` / `+*` in `≃L[ℝ]` / `≃ₐ[R]` / `≃+*` */
    subscript = '';
    /** @type {string} bracketed scalar ring, e.g. `ℝ` — required by Lean notation, elided in LaTeX */
    modifier = '';

    /** Plain `≃`, measurable `≃ᵐ`, algebra `≃ₐ[R]`, continuous linear `≃L[ℝ]`, or `≃+*`. */
    opStr() {
        let op = '≃';
        if (this.subscript) {
            op += this.subscript;
            if (this.modifier) op += `[${this.modifier}]`;
        } else if (this.superscript) {
            op += this.superscript;
        }
        return op;
    }

    get operator() {
        return this.opStr();
    }

    /** `≃L[ℝ]` renders as `\simeq_L`; the scalar bracket is omitted (same convention as `⟂ᵢ[π]`). */
    opLatex() {
        let op = this.command;
        if (this.subscript) op += `_{${this.subscript}}`;
        return op;
    }

    strFormat() {
        return this.opJoin(this.opStr());
    }

    latexFormat() {
        const sep = this.sep();
        return `{%s} ${this.opLatex()}${sep}{%s}`;
    }

    latexArgs(syntax) {
        if (syntax) syntax[this.operator] = true;
        return super.latexArgs(syntax);
    }
}
export class Lean_approx extends LeanRelational {
    static { this.register(); }

    static input_priority = 50;

    get operator() {
        return '≈';
    }

    get pathToken() {
        return "XEq";
    }

    latexArgs(syntax) {
        if (syntax) syntax['≈'] = true;
        return super.latexArgs(syntax);
    }
}
export class Lean_asymp extends LeanRelational {
    static { this.register(); }

    static input_priority = 50;

    get operator() {
        return '≍';
    }

    /** `≍` is `HEq` (heterogeneous equality); see `Def/Lean/Expr.lean`. */
    get pathToken() {
        return "HEq";
    }

    latexArgs(syntax) {
        if (syntax) syntax['≍'] = true;
        return super.latexArgs(syntax);
    }
}
/**
 * `a ＝ b` — heterogeneous equality from `Notation/Logic/HEqual.lean`
 * (`infix:50 " ＝ " => HEqual.hEqual`). Distinct from `≍` (`HEq`).
 */
export class LeanHEqual extends LeanRelational {
    static { this.register(); }

    static input_priority = 50;

    get operator() {
        return '＝';
    }

    get command() {
        return '=';
    }

    latexArgs(syntax) {
        if (syntax) syntax['＝'] = true;
        return super.latexArgs(syntax);
    }
}

export class LeanDvd extends LeanRelational {
    static { this.register(); }

    static input_priority = 50;

    get command() {
        return '{\\color{red}{\\ \\mid\\ }}';
    }

    get operator() {
        return '∣';
    }

}

export class Lean_ll extends LeanRelational {
    static { this.register(); }

    get operator() {
        return '≪';
    }
}

export class Lean_gg extends LeanRelational {
    static { this.register(); }

    get operator() {
        return '≫';
    }
}
