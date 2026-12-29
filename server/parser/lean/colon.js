/**
 * Type ascription and declaration colon (`LeanColon`, `a : T`).
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { leanIsInfixContinue } from './utility.js';
import { LeanBinary } from './abstract.js';
import { Lean } from './base.js';

const L = Lean.classes;

/** Type ascription / declaration colon. */
export class LeanColon extends LeanBinary {
    static { this.register(); }

    static input_priority = 19;

    get operator() {
        return ':';
    }

    get command() {
        return ':';
    }

    isSliceIndex() {
        const parent = this.parent;
        const index = parent instanceof L.LeanArgsCommaSeparated ? parent : this;
        const access = index.parent;
        return (access instanceof L.LeanGet && access.rhs === index) ||
            (access instanceof L.LeanGetElemQuote && access.args[1] === index);
    }

    /**
     * A colon in `Obj[index]` position is a slice: `s[:k]` → `{Slice: [lo, hi]}`.
     * Anywhere else it is only a type ascription, so the type is dropped and the
     * JSON is just the variable's.
     */
    toJSON(ctx = { leaves: new Map() }) {
        if (this.isSliceIndex())
            return { Slice: [this.lhs.toJSON(ctx), this.rhs.toJSON(ctx)] };
        // `a:b:c` parses as `(a:b):c`: the inner colon's parent is a colon, not
        // a Get, so serialize the pair as a whole `Colon` node — otherwise the
        // stop (`b`) is dropped as if it were a type ascription.
        let node = this;
        while (node.parent instanceof L.LeanColon && node.parent.lhs === node)
            node = node.parent;
        if (node.isSliceIndex())
            return { Colon: [this.lhs.toJSON(ctx), this.rhs.toJSON(ctx)] };
        return this.lhs.toJSON(ctx);
    }

    insert(caret, func, type) {
        if (this.rhs === caret && !(caret instanceof L.LeanCaret) && type !== 'modifier') {
            const c = new L.LeanCaret(this.indent, caret.level);
            const Ctor = typeof func === 'string' ? L[func] : func;
            this.rhs = new L.LeanArgsSpaceSeparated(
                [caret, new Ctor(c, this.indent, caret.level)],
                this.indent,
                caret.level,
            );
            return c;
        }
        if (this.parent) return this.parent.insert(this, func, type);
    }

    /**
     * `(h : P) : -- note` at the end of a signature: like `LeanBy.insert_line_comment`, keep the
     * comment until `insert_newline` opens the statements block, then make it the block's first line.
     */
    insert_line_comment(caret, comment) {
        if (caret instanceof L.LeanCaret && this.rhs === caret && this.pendingComment === undefined) {
            this.pendingComment = comment;
            return caret;
        }
        return super.insert_line_comment(caret, comment);
    }

    insert_newline(caret, newline_count, indent, next) {
        const {pendingComment} = this;
        delete this.pendingComment;
        if (this.rhs === caret) {
            if (!(caret instanceof L.LeanCaret) && indent > this.indent && leanIsInfixContinue(next)) {
                // The operator is the first token of this line (`∧` / `^` / `=`).
                caret.pendingOpLead = indent;
                return caret;
            }
            // `sup[θ, t]\n  ‖∇[θ] x‖ < ∞` — limits ops need their body on the next line, same as
            // a same-line `sup[θ, t] ‖∇[θ] x‖ < ∞` (ArgsSpaceSeparated then relational). Without
            // this, paren.arg becomes ArgsIndented and given-html drops/mis-zips the binder.
            if (
                !(caret instanceof L.LeanCaret) && indent > this.indent &&
                caret instanceof L.LeanGet
            ) {
                const {base, indices} = caret.collectGetElemChain();
                if (L.LeanGet.limitsOperator(base, indices))
                    return caret;
            }
            // After promote, binder-only limits bigop still needs a newline body (rare).
            if (
                !(caret instanceof L.LeanCaret) && indent > this.indent &&
                caret instanceof L.LeanLimitsBigOp && !caret.scope
            )
                return caret;
            if (caret instanceof L.LeanCaret && indent >= this.indent) {
                if (indent === this.indent) indent = this.indent + 2;
                caret.indent = indent;
                const stmts = new L.LeanStatements([caret], indent, caret.level);
                if (pendingComment !== undefined) stmts.unshift(new L.LeanLineComment(pendingComment, indent, caret.level));
                this.replace(caret, stmts);
                return caret;
            }
            if (caret instanceof L.LeanStatements && indent === this.indent && this.parent instanceof L.LeanParenthesis)
                return caret;
            // `have h : Tendsto (f)\n      atTop (𝓝 0) := …` — a deeper line continues a complete type;
            // without this the line escapes to the enclosing statements and `:=` binds outside the `have`.
            if (
                this.parent instanceof L.LeanLet && indent > this.indent && next !== ':' &&
                (caret instanceof L.LeanArgsSpaceSeparated || caret instanceof L.LeanToken ||
                    caret instanceof L.LeanProperty || caret instanceof L.LeanParenthesis)
            ) {
                const $new = new L.LeanCaret(indent, caret.level);
                const nl = new L.LeanArgsNewLineSeparated([$new], indent, $new.level);
                const c = nl.push_newlines(newline_count - 1);
                this.replace(caret, new L.LeanArgsIndented(caret, nl, caret.indent, c.level));
                return c;
            }
        }
        if (pendingComment !== undefined && this.rhs === caret) caret = caret.push_line_comment(pendingComment);
        return super.insert_newline(caret, newline_count, indent, next);
    }

    is_indented() {
        return false;
    }

    peelLatexCoe() {
        return this.lhs.peelLatexCoe();
    }

    /**
     * `(0 : Tensor α [n, m])` / `(1 : Tensor α [n, m])` → shape cells for `\mathbf{0}_{n,m}`.
     * @returns {Lean[] | null}
     */
    tensorTypeShape() {
        let ty = this.rhs;
        if (ty instanceof L.LeanParenthesis) ty = ty.arg;
        if (!(ty instanceof L.LeanArgsSpaceSeparated)) return null;
        const args = ty.args.filter((a) => !(a instanceof L.LeanCaret));
        if (args.length < 2) return null;
        const head = args[0];
        if (!(head instanceof L.LeanToken) || head.text !== 'Tensor') return null;
        const shape = args[args.length - 1];
        if (shape instanceof L.LeanBracket) {
            const inner = shape.arg;
            if (!inner || inner instanceof L.LeanCaret) return [];
            if (inner instanceof L.LeanArgsCommaSeparated)
                return inner.args.filter((a) => !(a instanceof L.LeanCaret));
            return [inner];
        }
        return [shape];
    }

    isZeroOneTensor() {
        const lhs = this.lhs;
        return (
            lhs instanceof L.LeanToken &&
            (lhs.text === '0' || lhs.text === '1') &&
            this.tensorTypeShape() != null
        );
    }

    latexFormat() {
        if (this.isZeroOneTensor()) return `\\mathbf{${this.lhs.text}}_{%s}`;
        return super.latexFormat();
    }

    latexArgs(syntax) {
        if (this.isZeroOneTensor()) {
            const dims = this.tensorTypeShape();
            return [dims.map((d) => d.toLatex(syntax)).join(',')];
        }
        return super.latexArgs(syntax);
    }

    /** `:i` / `:i, :j` inside `y[...]` stay tight; ascriptions keep spaces. */
    isGetElemIndexColon() {
        const p = this.parent;
        if (p instanceof L.LeanGet) return true;
        if (p instanceof L.LeanLimitsBigOp) return true;
        if (p instanceof L.LeanArgsCommaSeparated && (
            p.parent instanceof L.LeanGet || p.parent instanceof L.LeanLimitsBigOp
        )) return true;
        return false;
    }

    sep() {
        const rhs = this.rhs;
        return rhs instanceof L.LeanStatements ? '\n' : (rhs instanceof L.LeanCaret || this.isGetElemIndexColon() ? '' : ' ');
    }

    strArgs() {
        let lhs = this.lhs;
        const rhs = this.rhs;
        if (lhs instanceof L.LeanArgsNewLineSeparated) {
            const la = lhs.args;
            const tail = la.slice(1).map((arg) => String(arg));
            lhs = [String(la[0]), ...tail].join('\n');
        }
        return [lhs, rhs];
    }

    static isPrecedenceToken(text) {
        return /^(?:\d+|max|min|lead)$/.test(text);
    }

    get syntaxPrecedence() {
        if (!(this.rhs instanceof L.LeanToken && LeanColon.isPrecedenceToken(this.rhs.text))) return false;
        // Includes annotations inside grammar groups such as withoutPosition(term:60).
        for (let p = this.parent; p; p = p.parent) {
            if (p instanceof L.LeanDef) return p.constructor === L.LeanSyntax || p instanceof L.LeanMacro;
            if (p instanceof L.LeanGet) return false;
        }
        return false;
    }

    insert_word(caret, word) {
        const token = super.insert_word(caret, word);
        const decl = this.parent;
        // Continue the grammar after the complete x:term:prec binder.
        if (decl instanceof LeanColon && decl.macroBinder && this.syntaxPrecedence) return decl;
        const header = decl?.constructor === L.LeanSyntax || decl instanceof L.LeanMacro;
        if (!header && !(decl instanceof L.LeanAssign && decl.parent?.isNamedParser) &&
            !(decl instanceof L.LeanParenthesis && L.LeanSyntax.containsAtom(decl))) return token;
        if (!this.syntaxPrecedence && !this.macroBinder) return token;
        // In `syntax:80` there is no grammar atom to annotate.
        if (header && this.lhs instanceof L.LeanCaret) {
            const value = this.rhs.text;
            decl.priority = /^\d+$/.test(value) ? Number(value) : value;
            decl.assignment = this.lhs;
            return decl.assignment;
        }
        // In `... term:81 " ^ "` only the final atom owns the precedence.
        if (this.lhs instanceof L.LeanArgsSpaceSeparated) {
            const seq = this.lhs;
            this.lhs = seq.args.pop();
            this.indent = this.lhs.indent;
            seq.parent = decl;
            decl.replace(this, seq);
            seq.push(this);
        } else {
            decl.replace(this, new L.LeanArgsSpaceSeparated([this], this.indent, this.level));
        }
        return this;
    }

    strFormat() {
        if (this.lhs instanceof L.LeanCaret && this.parent?.parent instanceof L.LeanElabRules)
            return '%s: %s';
        if (this.macroBinder || this.syntaxPrecedence) return '%s:%s';
        const sep = this.sep();
        // An anonymous binder (`let : T := v` / `have : T := v`) has no operand
        // before the colon: its lhs is an empty caret stamped with the previous
        // line. That phantom line must not be read as "the colon was written on
        // its own line", which would insert a newline the source does not have.
        const lhsEnd = this.lhs instanceof L.LeanCaret ? -1 : Lean.lastSourceLine(this.lhs);
        // `:\n` was parsed on its own line after the binders. The cursor caret
        // that used to hold that break is dropped in `push_binary`.
        if (typeof this._birthLine === 'number' && lhsEnd >= 0 && this._birthLine > lhsEnd) {
            const binders = this.lhs instanceof L.LeanArgsIndented ? this.lhs.rhs : this.lhs;
            const ind = binders instanceof L.LeanArgsNewLineSeparated ? (binders.indent ?? 0) : (this.lhs?.indent ?? 0);
            return `%s\n${' '.repeat(ind)}${this.operator}${sep}%s`;
        }
        let first = '%s';
        if (!this.isGetElemIndexColon()) {
            if (sep === ' ') {
                first += ' ';
            } else if (sep === '\n') {
                const lhsNode = this.lhs;
                // `lemma main:\n-- imply` stays tight; `{binders} :\n-- imply` and indented binder blocks
                // `  (h : …) :\n-- imply` keep a space before `:`.
                if (lhsNode instanceof L.LeanBrace || lhsNode instanceof L.LeanParenthesis || lhsNode instanceof L.LeanArgsIndented)
                    first += ' ';
            }
        }
        return `${first}${this.operator}${sep}%s`;
    }
}
