/**
 * Negation: `Lean_lnot` (`¬`) and `LeanNot` (`!`).
 *
 * `LeanNot.is_indented` checks `LeanStatements` via `instanceof`.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { LeanProp } from './utility.js';
import { LeanUnary } from './abstract.js';
import { Lean } from './base.js';

const L = Lean.classes;

/** Logical not `¬`. */
export class Lean_lnot extends LeanProp(LeanUnary) {
    static { this.register(); }

    static input_priority = 40;

    get operator() {
        return '¬';
    }

    get pathToken() {
        return "Not";
    }

    /** Keep the `Not` head: `¬P` fingerprints as `{Not: …}`, not as its argument. */
    toJSON(ctx = { leaves: new Map() }) {
        return { [this.pathToken]: this.arg.toJSON(ctx) };
    }

    strFormat() {
        return `${this.operator}%s`;
    }
}

export class LeanNot extends LeanUnary {
    static { this.register(); }

    static input_priority = 40;

    get operator() {
        return '!';
    }

    get command() {
        return '\\text{!}';
    }

    get isVectorLiteral() {
        return !this.space && this.arg instanceof L.LeanBracket && !this.subscript;
    }

    get isBracketNotation() {
        return !this.space && (this.arg instanceof L.LeanBracket ||
            this.arg instanceof LeanNot && this.arg.isVectorLiteral);
    }

    insert_space(caret) {
        if (caret instanceof L.LeanCaret) this.space = (this.space ?? '') + ' ';
        return caret;
    }

    isProp() {
        return !this.isBracketNotation;
    }

    append(node, kind) {
        if (this.isBracketNotation)
            return L.LeanPairedGroup.prototype.append.call(this, node, kind);
        return super.append(node, kind);
    }

    is_indented() {
        return this.parent instanceof L.LeanStatements;
    }

    latexFormat() {
        if (this.subscript) return `!_{${L.LeanToken.subscript[this.subscript]}}%s`;
        if (this.isBracketNotation) return '!%s';
        return `${this.command} %s`;
    }

    strFormat() {
        return `!${this.subscript ?? ''}${this.space ?? ''}%s`;
    }
}
