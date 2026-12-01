/**
 * Abstract boolean-valued binary base (`LeanBinaryBoolean`).
 *
 * Relational comparisons, membership, and logic connectives extend this.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { LeanProp, leanIsInfixContinue } from './utility.mjs';
import { LeanBinary } from './abstract.mjs';
import { Lean } from './base.mjs';

const L = Lean.classes;

export class LeanBinaryBoolean extends LeanProp(LeanBinary) {
    static { this.register(); }

    append(new_, type) {
        const {indent, level} = this;
        const caret = new L.LeanCaret(indent, level);
        if (typeof new_ === 'string') {
            const Ctor = L[new_];
            const newNode = new Ctor(caret, indent, level);
            this.rhs = new L.LeanArgsSpaceSeparated([this.rhs, newNode], indent, level);
            return caret;
        } else {
            this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, new_], indent, level));
            return new_;
        }
    }

    insert_colon(caret) {
        if (caret === this.rhs) {
            const newCaret = new L.LeanCaret(caret.indent, caret.level);
            this.parent.replace(this, new L.LeanColon(this, newCaret, caret.indent, caret.level));
            return newCaret;
        }
        return caret.push_binary(L.LeanColon);
    }

    insert_newline(caret, newline_count, indent, next) {
        if (this.rhs === caret && caret instanceof L.LeanCaret && indent >= this.indent) {
            caret.indent = indent;
            return caret;
        }
        if (this.rhs === caret && indent > this.indent && leanIsInfixContinue(next)) {
            caret.pendingOpLead = indent;
            return caret;
        }
        if (this.rhs === caret && indent > this.indent) {
            // `… = Matrix.vstack A⏎  B` — the deeper line is another argument of the
            // right-hand application, not a new `ArgsIndented` around the whole
            // comparison (which would make the equality the lhs of an application).
            if (caret instanceof L.LeanArgsSpaceSeparated && caret.args.length >= 2) {
                const c = new L.LeanCaret(indent, caret.level).stampFollowingLine(newline_count - 1);
                caret.push(c);
                return c;
            }
            return this.parent.push_args_indented(indent, newline_count, false);
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    is_indented() {
        const {parent} = this;
        return parent instanceof L.LeanStatements || (parent instanceof L.LeanArgsNewLineSeparated && this.indent > 0);
    }

    sep() {
        // The operator itself opens the next line (`lhs\n    ≤ rhs`).
        if (typeof this.opLeadIndent === 'number') return ' ';
        // `a ∈\n    s` keeps the break. A space glues the set onto the operator
        // line while the set's nodes stay stamped on the following line.
        if (this.rhs instanceof L.LeanArgsNewLineSeparated || this.rhs instanceof L.LeanStatements)
            return '\n';
        const lhsEnd = Lean.lastSourceLine(this.lhs);
        const rhsLine = this.rhs?.line;
        if (lhsEnd >= 0 && typeof rhsLine === 'number' && rhsLine > lhsEnd) return '\n';
        return ' ';
    }

    strFormat() {
        return this.opJoin(this.operator);
    }
}
