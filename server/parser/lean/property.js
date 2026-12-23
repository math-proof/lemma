/**
 * Field access `a.b` (`LeanProperty`).
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { LeanBinary } from './abstract.js';
import { Lean } from './base.js';

const L = Lean.classes;

export class LeanProperty extends LeanBinary {
    static { this.register(); }

    static input_priority = 81; // LeanPow::$input_priority + 1

    /**
     * `Matrix.softmax A` / `Function.softmax x` / `Foo.bar x`: a
     * `Capitalised.member` token is a namespace/class call, not the `x.member`
     * method. Single-letter tokens (`Kᵀ`, `Vᵀ`, `A`, `M`) are variables.
     */
    static isNamespace(lhs) {
        return lhs instanceof L.LeanToken && /^\p{Lu}[\p{L}\p{N}_]+$/u.test(lhs.text || '');
    }

    get stack_priority() {
        // Field projection is an atom: tighter than `infixl:100` (`⊙`, `⊗`), so
        // `A.exp ⊙ M` is `(A.exp) ⊙ M`, not `A.(exp ⊙ M)`.
        return 101;
    }

    get operator() {
        return '.';
    }

    get command() {
        return '.';
    }

    get fieldName() {
        const attr = this.rhs;
        return attr instanceof L.LeanToken ? attr.text || "" : "";
    }

    get pathToken() {
        const field = this.fieldName;
        // `band_part` → `BandPart`: snake_case members are PascalCase in fingerprints.
        return field
            ? field.split('_').map((s) => s.charAt(0).toUpperCase() + s.slice(1)).join('')
            : super.pathToken;
    }

    /**
     * `obj.attribute` → `{Attribute: [obj]}`: the receiver is an argument,
     * so `(n - k).partitionCount` → `{"PartitionCount":[{"Sub":["_","_"]}]}`.
     * `Namespace.attribute` has no receiver argument. As an application head, the parent `LeanArgsSpaceSeparated` owns the JSON
     * (`obj.attribute a b`).
     */
    toJSON(ctx = { leaves: new Map() }) {
        if (!this.fieldName) return super.toJSON(ctx);
        // `Complex.I` / `Complex.ImaginaryUnit` is a nullary constant: literal leaf `I`.
        if ((this.fieldName === 'I' || this.fieldName === 'ImaginaryUnit') &&
            this.lhs instanceof L.LeanToken && this.lhs.text === 'Complex')
            return 'I';
        const parent = this.parent;
        if (parent instanceof L.LeanArgsSpaceSeparated && parent.args[0] === this)
            return parent.toJSON(ctx);
        const args = LeanProperty.isNamespace(this.lhs) ? [] : [this.lhs.toJSON(ctx)];
        return { [this.pathToken]: args };
    }

    equals(other) {
        if (other instanceof LeanProperty) {
            return this.lhs.equals(other.lhs) && this.rhs.equals(other.rhs);
        }
        return false;
    }

    insert(caret, func, type) {
        if (this.rhs === caret) {
            if (caret instanceof L.LeanCaret) {
                if (func.startsWith('Lean_')) {
                    return this.insert_word(caret, func.slice(5));
                }
            } else if (type === 'modifier') {
                return this.parent.insert(this, func, type);
            } else {
                const newCaret = new L.LeanCaret(this.indent, caret.level);
                this.parent.replace(
                    this,
                    new L.LeanArgsSpaceSeparated(
                        [this, new (L[func])(newCaret, newCaret.indent, newCaret.level)],
                        this.indent,
                        newCaret.level
                    )
                );
                return newCaret;
            }
        }
        throw new Error(`insert is unexpected for ${this.constructor.name}`);
    }

    insert_left(caret, func, prevToken = '') {
        if (func === 'LeanDoubleAngleQuotation') {
            return caret.push_left(func, prevToken);
        }
        // `Name.{u}` universe application: `{` is the field, not a separate argument.
        // A space-separated reprint (`Name. {u}`) is not valid Lean.
        if (func === 'LeanBrace' && caret instanceof L.LeanCaret && this.rhs === caret) {
            const inner = new L.LeanCaret(caret.indent, caret.level);
            const brace = new L.LeanBrace(inner, caret.indent, caret.level);
            this.replace(caret, brace);
            return inner;
        }
        if (this.parent) {
            return this.parent.insert_left(this, func, prevToken);
        }
    }

    insert_newline(caret, newline_count, indent, next) {
        if (this.parent instanceof L.LeanTactic && indent > this.indent) {
            return this.parent.push_args_indented(indent, newline_count, false);
        }
        return this.parent.insert_newline(this, newline_count, indent, next);
    }

    insert_tactic(caret, token) {
        return this.insert_word(caret, token);
    }

    insert_unary(caret, func) {
        if (this.parent) {
            return this.parent.insert_unary(this, func);
        }
    }

    insert_word(caret, word) {
        if (caret instanceof L.LeanCaret) {
            return super.insert_word(caret, word);
        }
        if (this.parent) {
            return this.parent.insert_word(this, word);
        }
    }

    is_indented() {
        const parent = this.parent;
        return parent instanceof L.LeanArgsCommaNewLineSeparated ||
            parent instanceof L.LeanArgsNewLineSeparated ||
            parent instanceof L.LeanStatements ||
            (parent instanceof L.LeanArgsIndented && parent.rhs === this) ||
            L.LeanIte.branchIndented(this);
    }

    isProp(vars) {
        const rhs = this.rhs;
        if (rhs instanceof L.LeanToken) {
            switch (rhs.text) {
                case 'Infinite':
                case 'Infinitesimal':
                case 'InfinitePos':
                case 'InfiniteNeg':
                    return true;
            }
        }
    }

    is_space_separated() {
        const rhs = this.rhs;
        if (rhs instanceof L.LeanToken) {
            switch (rhs.text) {
                case 'arg':
                    if (!LeanProperty.isNamespace(lhs)) return [lhs.toLatex(syntax)];
                    break;
                case 'cos':
                case 'sin':
                case 'tan':
                case 'cot':
                case 'log':
                case 'arctan':
                    return true;
            }
        }
        return false;
    }

    latexArgs(syntax = null) {
        const [lhs, rhs] = this.args;
        var arg;
        if (rhs instanceof L.LeanToken) {
            switch (rhs.text) {
                case 'exp':
                    arg = '%s';
                    if (lhs instanceof L.LeanToken) {
                        switch (lhs.text) {
                            case 'Real':
                            case 'Complex':
                            case 'Exp':
                                arg = null;
                        }
                    }
                    if (arg) {
                        let base = this.lhs;
                        if (base instanceof L.LeanParenthesis && base.isLatexArgAscription())
                            base = L.LeanParenthesis.peelNestedTermAscription(base.latexContentArg().lhs);
                        else
                            base = L.LeanParenthesis.peelLatex(base);
                        return [base.toLatex(syntax)];
                    }
                    break;
                case 'log': {
                    // `Real.log` / `Log.log` are namespace calls;
                    // `x.log` is the method form. The log argument is always
                    // grouped, so a multiline or compound receiver cannot escape
                    // the function's scope.
                    if (lhs instanceof L.LeanToken) {
                        switch (lhs.text) {
                            case 'Real':
                            case 'Complex':
                            case 'Hyperreal':
                            case 'Log':
                                return [];
                        }
                    }
                    // `Matrix.log` is a namespace call, not the method `A.log`.
                    if (LeanProperty.isNamespace(lhs))
                        break;
                    let arg = this.lhs;
                    if (arg instanceof L.LeanParenthesis && arg.isLatexArgAscription())
                        arg = L.LeanParenthesis.peelNestedTermAscription(arg.latexContentArg().lhs);
                    else
                        arg = L.LeanParenthesis.peelLatex(arg);
                    return [arg.toLatex(syntax)];
                }
                case 'cos':
                case 'sin':
                case 'tan':
                case 'cot':
                case 'arctan': {
                    // `Real.sin` / `Hyperreal.sin` / `Real.arctan` — namespace prefix drops
                    // (applied form is LeanArgs). `θ.sin` / `θ.arctan` keep the receiver.
                    if (lhs instanceof L.LeanToken) {
                        switch (lhs.text) {
                            case 'Real':
                            case 'Complex':
                            case 'Hyperreal':
                            case 'Cos':
                            case 'Sin':
                            case 'Tan':
                            case 'Cot':
                            case 'Log':
                            case 'Arctan':
                                return [];
                        }
                    }
                    return [this.lhs.toLatex(syntax)];
                }
                case 'fmod':
                    return [this.lhs.toLatex(syntax)];
                case 'card':
                    // `Finset.card s` is printed by `LeanArgsSpaceSeparated` as `|s|`.
                    // This arm is `s.card`.
                    if (!(lhs instanceof L.LeanToken && this.parent instanceof L.LeanArgsSpaceSeparated && this.parent.args[0] === this)) {
                        let arg = this.lhs;
                        if (arg instanceof L.LeanParenthesis && !(arg.arg instanceof L.LeanColon))
                            arg = arg.arg;
                        return [arg.toLatex(syntax)];
                    }
                    break;
                case 'softmax': {
                    if (syntax) syntax.softmax = true;
                    // `x.softmax` is a method; `Matrix.softmax A` / `Function.softmax x` is a
                    // namespace call: print `\operatorname{softmax}` and let the surrounding
                    // application supply the argument (never `softmax(Function)`).
                    if (LeanProperty.isNamespace(this.lhs)) return [];
                    // The format already wraps the argument in `\left(...\right)`, so an
                    // explicit source parenthesis around a plain expression would render
                    // as `softmax((…))`. Unwrap it like `card` / `det` / `sqrt` do.
                    let arg = this.lhs;
                    if (arg instanceof L.LeanParenthesis && !(arg.arg instanceof L.LeanColon))
                        arg = arg.arg;
                    return [arg.toLatex(syntax)];
                }
                case 'sigmoid':
                    return [this.lhs.toLatex(syntax)];
                case 'factorial':
                    return [this.lhs.toLatex(syntax)];
                case 'det': {
                    // `Matrix.det M` / `Tensor.det M` is printed by `LeanArgsSpaceSeparated` as `|M|`.
                    // This arm is `M.det`.
                    if (!(lhs instanceof L.LeanToken && this.parent instanceof L.LeanArgsSpaceSeparated && this.parent.args[0] === this)) {
                        let arg = this.lhs;
                        if (arg instanceof L.LeanParenthesis && !(arg.arg instanceof L.LeanColon))
                            arg = arg.arg;
                        return [arg.toLatex(syntax)];
                    }
                    break;
                }
                case 'sign': {
                    // `(k - i : ℤ).sign` → `sign(k - i)`; `Int.sign x` stays a namespace call.
                    if (!(lhs instanceof L.LeanToken && this.parent instanceof L.LeanArgsSpaceSeparated && this.parent.args[0] === this)) {
                        let arg = this.lhs;
                        if (arg instanceof L.LeanParenthesis) arg = arg.arg;
                        if (arg instanceof L.LeanColon) arg = arg.lhs;
                        return [arg.toLatex(syntax)];
                    }
                    break;
                }
                case 'natAbs': {
                    let arg = this.lhs;
                    if (arg instanceof L.LeanParenthesis) arg = arg.arg;
                    if (arg instanceof L.LeanColon) arg = arg.lhs;
                    return [arg.toLatex(syntax)];
                }
                case 'toReal':
                    // ENNReal→ℝ: `ℙ[…](…).toReal` — keep the paren so Prob short-form / `\middle|` still run
                    return [this.lhs.toLatex(syntax)];
                case 'chiSquare':
                    // bare `Real.chiSquare` -> mathcal X^2 (applied form is LeanArgs).
                    if (lhs instanceof L.LeanToken && lhs.text === 'Real') return [];
                    break;
                case 'sqrt': {
                    // (n : R).sqrt / x.sqrt -> \sqrt{...}; bare Real.sqrt stays dotted
                    if (lhs instanceof L.LeanToken && (lhs.text === 'Real' || lhs.text === 'Complex'))
                        break;
                    let arg = this.lhs;
                    if (arg instanceof L.LeanParenthesis) arg = arg.arg;
                    if (arg instanceof L.LeanColon) arg = arg.lhs;
                    return [arg.toLatex(syntax)];
                }
            }
        }
        return super.latexArgs(syntax);
    }

    latexFormat() {
        const [lhs, rhs] = this.args;
        var arg;
        if (rhs instanceof L.LeanToken) {
            switch (rhs.text) {
                case 'exp':
                    arg = '%s';
                    if (lhs instanceof L.LeanToken) {
                        switch (lhs.text) {
                            case 'Real':
                            case 'Complex':
                            case 'Exp':
                                arg = null;
                        }
                    }
                    if (arg) {
                        return '{\\color{RoyalBlue} e} ^ {%s}';
                    }
                    break;
                case 'arg':
                    if (!LeanProperty.isNamespace(lhs)) return '\\arg {%s}';
                    break;
                case 'log': {
                    // Namespace calls drop the qualifier; the method form keeps
                    // an explicit group around the complete receiver.
                    if (lhs instanceof L.LeanToken) {
                        switch (lhs.text) {
                            case 'Real':
                            case 'Complex':
                            case 'Hyperreal':
                            case 'Log':
                                return '\\log';
                        }
                    }
                    if (LeanProperty.isNamespace(lhs))
                        break;
                    return '\\log\\left({%s}\\right)';
                }
                case 'cos':
                case 'sin':
                case 'tan':
                case 'cot':
                case 'arctan': {
                    // Namespace `Hyperreal.sin` / `Real.arctan` → `\sin` / `\tan^{-1}`.
                    // Method `θ.sin` and composed `θ.arctan.sin` use the same commands.
                    const cmd = rhs.text === 'arctan'
                        ? '\\tan^{-1}'
                        : `\\${rhs.text}`;
                    if (lhs instanceof L.LeanToken) {
                        switch (lhs.text) {
                            case 'Real':
                            case 'Complex':
                            case 'Hyperreal':
                            case 'Cos':
                            case 'Sin':
                            case 'Tan':
                            case 'Cot':
                            case 'Log':
                            case 'Arctan':
                                return rhs.text === 'arctan'
                                    ? '\\tan^{-1}'
                                    : `\\${rhs.text}`;
                        }
                    }
                    return `${cmd} {%s}`;
                }
                case 'fmod':
                    return '{%s} {\\color{red}\\%%}';
                case 'card':
                    // `s.card` → bars. `Finset.card s` is the space-separated application.
                    if (!(lhs instanceof L.LeanToken && this.parent instanceof L.LeanArgsSpaceSeparated && this.parent.args[0] === this)) {
                        return '\\left|{%s}\\right|';
                    }
                    break;
                case 'epsilon':
                    if (lhs instanceof L.LeanToken && lhs.text === 'Hyperreal') {
                        return '0^+';
                    }
                    break;
                case 'omega':
                    if (lhs instanceof L.LeanToken && lhs.text === 'Hyperreal') {
                        return '\\infty';
                    }
                    break;
                case 'sigmoid':
                    return '{\\color{RoyalBlue}\\sigma}\\left(%s\\right)';
                case 'factorial':
                    return '{%s}\\ {!}';
                case 'det':
                    // `M.det` → bars. `Matrix.det M` is the space-separated application.
                    if (!(lhs instanceof L.LeanToken && this.parent instanceof L.LeanArgsSpaceSeparated && this.parent.args[0] === this)) {
                        return '\\left|{%s}\\right|';
                    }
                    break;
                case 'softmax':
                    // `x.softmax` → `softmax(x)`; namespace `Matrix.softmax` / `Function.softmax`
                    // → bare `softmax`, with the argument supplied by the application.
                    if (LeanProperty.isNamespace(lhs)) return '\\operatorname{softmax}';
                    return '\\operatorname{softmax}\\left({%s}\\right)';
                case 'sign':
                    // `x.sign` → `sign(x)`; `Int.sign x` / `Complex.sign z` keep the namespace.
                    if (!(lhs instanceof L.LeanToken && this.parent instanceof L.LeanArgsSpaceSeparated && this.parent.args[0] === this))
                        return '\\operatorname{sign}\\left({%s}\\right)';
                    break;
                case 'natAbs':
                    return '\\left|{%s}\\right|';
                case 'toReal':
                    return '%s';
                case 'chiSquare':
                    // bare `Real.chiSquare` -> mathcal X^2 (Def Part2).
                    if (lhs instanceof L.LeanToken && lhs.text === 'Real') return '\\mathcal{X}^{2}';
                    break;
                case 'sqrt':
                    // (n : R).sqrt / x.sqrt -> \sqrt{...} (same as unicode)
                    if (lhs instanceof L.LeanToken && (lhs.text === 'Real' || lhs.text === 'Complex'))
                        break;
                    return '\\sqrt{%s}';
            }
        }
        return `{%s}${this.command}{%s}`;
    }

    push_attr(caret) {
        return super.push_attr(caret);
    }

    push_token(word) {
        const level = this.level;
        const newToken = new L.LeanToken(word, this.indent, level);
        this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, newToken], this.indent, level));
        return newToken;
    }

    regexp() {
        const str = String(this.rhs);
        const func = str.charAt(0).toUpperCase() + str.slice(1);
        let regexp = this.lhs.regexp().map(expr => `${func}${expr}`);
        regexp.push(`${func}_`);
        return regexp;
    }

    sep() {
        return '';
    }

    strFormat() {
        return `%s${this.operator}%s`;
    }

    // JS-only extensions (alphabetical order)

    /** Unwrap LeanArgsSpaceSeparated to get the actual token (handles import/open dotted names). */
    strArgs() {
        let rhs = this.rhs;
        if (rhs instanceof L.LeanArgsSpaceSeparated && rhs.args.length === 2 && rhs.args[0] instanceof L.LeanCaret) {
            rhs = rhs.args[1];
        }
        return [this.lhs, rhs];
    }

}
