/**
 * Abstract argument bases: `LeanArgs`, `LeanUnary`, `LeanBinary`.
 *
 * `LeanUnary` and `LeanBinary` are concrete classes.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { leanSubtreeContains, token2classname } from './utility.js';
import { Lean, jsonHead } from './base.js';

const L = Lean.classes;

/**
 * Cartesian product of string columns (port of `itertools\product` in `LeanArgs::regexp`).
 * @param {string[][]} cols
 * @returns {string[][]}
 */
function regexpProductCols(cols) {
    if (cols.length === 0) return [[]];
    const [first, ...rest] = cols;
    const tail = regexpProductCols(rest);
    const out = [];
    for (const x of first) {
        for (const t of tail) {
            out.push([x, ...t]);
        }
    }
    return out;
}

export class LeanArgs extends Lean {
    static { this.register(); }

    static input_priority = 47;

    /**
     * Deep-clone `args` and reparent children (same pattern as `LeanArgs::__clone` / `Lean.prototype.clone`).
     * @returns {this}
     */
    clone() {
        const copy = super.clone();
        copy.args = this.args.map((a) => {
            if (a == null) return a;
            if (typeof a.clone === 'function') return a.clone();
            return a;
        });
        for (const a of copy.args) {
            if (a && typeof a === 'object') a.parent = copy;
        }
        return copy;
    }

    /**
     * @param {Lean[]} args
     * @param {number} indent
     * @param {number} level
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(args, indent, level, parent = null) {
        super(indent, level, parent);
        this.args = args;
        for (const a of args) if (a) a.parent = this;
    }

    get func() {
        const name = this.constructor.name;
        const raw = name.replace(/^Lean_?/, '');
        // `LeanXxx` CamelCase classes (e.g. `LeanDef`, `LeanTheorem`) derive a
        // lowercase keyword (`def`, `theorem`). `Lean_xxx` underscore classes are
        // already lowercase after the strip, so they are untouched. Multi-word
        // keywords whose class name is not a simple capitalization (e.g.
        // `macro_rules` → `LeanMacroRules`) override `func` explicitly.
        return /^Lean[A-Z]/.test(name) ? raw.charAt(0).toLowerCase() + raw.slice(1) : raw;
    }

    get command() {
        return '\\' + this.func;
    }

    insert_calc(caret) {
        const last = this.args[this.args.length - 1];
        if (last === caret && caret instanceof L.LeanCaret) {
            this.replace(caret, new L.LeanCalc(caret, caret.indent, caret.level));
            return caret;
        }
        throw new Error(`insert_calc: unexpected for ${this.constructor.name}`);
    }

    /**
     * An `if` arriving at the trailing caret of any argument list starts an
     * `LeanIte` there (`f [a, if p then x else y]`, `g (if p then x else y)`).
     * Only the last caret is consumed; otherwise the keyword is not at a hole
     * and we defer to an enclosing handler. `LeanArgsNewLineSeparated` overrides
     * this identically; the base definition covers comma-/space-separated lists
     * (and any other `LeanArgs` subclass) so an `if` inside a bracket that is a
     * function argument no longer falls through to `LeanBracket` and throws.
     */
    insert_if(caret) {
        if (!(caret instanceof L.LeanCaret)) return undefined;
        const last = this.args[this.args.length - 1];
        if (last !== caret) return undefined;
        this.replace(caret, new L.LeanIte([caret], caret.indent, caret.level));
        return caret;
    }

    insert_tactic(caret, func) {
        if (caret instanceof L.LeanCaret) {
            // A nullary tactic (`simp`) reuses the statement caret opened on the
            // previous line. The empty argument is the tactic line.
            if (Lean.currentLine != null && typeof caret.line === 'number' && caret.line < Lean.currentLine)
                caret.line = Lean.currentLine;
            this.replace(caret, new L.LeanTactic(func, caret, caret.indent, caret.level));
            return caret;
        }
        return this.insert_word(caret, func);
    }

    toJSON(ctx = { leaves: new Map() }) {
        const mapped = this.args.map((a) => (a == null ? a : a.toJSON(ctx)));
        let i = 0;
        while (i < mapped.length && mapped[i] === '') i++;
        let j = mapped.length;
        while (j > i && mapped[j - 1] === '') j--;
        return i === 0 && j === mapped.length ? mapped : mapped.slice(i, j);
    }

    push_args_indented(indent, newline_count, functionCall = true) {
        const end = this.args[this.args.length - 1];
        if (
            !functionCall ||
            end instanceof L.LeanToken ||
            end instanceof L.LeanProperty ||
            end instanceof L.LeanParenthesis
        ) {
            // `(\n  body)`: the unfilled hole was opened on the parenthesis line.
            // The body is a new caret; this hole stays empty and sits on the body line.
            if (end instanceof L.LeanCaret) end.stampFollowingLine();
            const caret = new L.LeanCaret(indent, end.level).stampFollowingLine();
            const nl = new L.LeanArgsNewLineSeparated([caret], indent, caret.level);
            const c = nl.push_newlines(newline_count - 1);
            this.replace(end, new L.LeanArgsIndented(end, nl, this.indent, c.level));
            return c;
        }
    }

    regexp() {
        const f = this.func;
        const head = f.length > 0 ? f.charAt(0).toUpperCase() + f.slice(1) : f;
        const cols = this.args.map((arg) => [...arg.regexp(), '_']);
        return regexpProductCols(cols).map((list) => head + list.join(''));
    }

    /**
     * @returns {Lean[]}
     */
    strip_parenthesis() {
        return this.args.map((arg) => {
            if (!(arg instanceof L.LeanParenthesis)) return arg;
            // a tuple `(a, b)` / a `·` section `(· t)`: the parentheses are part of the term
            if (arg.latexParenRequired()) return arg;
            const inner = arg.arg;
            if (
                inner instanceof L.LeanMethodChaining ||
                inner instanceof L.Lean_rightarrow ||
                inner instanceof L.LeanColon
            )
                return arg;
            return inner;
        });
    }

    *traverse() {
        yield this;
        for (const arg of this.args) {
            if (arg != null) yield* arg.traverse();
        }
    }
}

export class LeanUnary extends LeanArgs {
    static { this.register(); }

    static input_priority = 47;

    constructor(arg, indent, level, parent = null) {
        super([], indent, level, parent);
        this.args = [arg];
        arg.parent = this;
    }

    get arg() {
        return this.args[0];
    }
    set arg(v) {
        this.args[0] = v;
        v.parent = this;
    }

    insert_if(caret) {
        if (this.arg === caret && caret instanceof L.LeanCaret) {
            this.arg = new L.LeanIte([caret], caret.indent, caret.level);
            return caret;
        }
        if (this.parent && typeof this.parent.insert_if === 'function') return this.parent.insert_if(caret);
        throw new Error(`insert_if is unexpected for ${this.constructor.name}`);
    }

    toJSON(ctx = { leaves: new Map() }) {
        return this.arg.toJSON(ctx);
    }

    replace(oldNode, newNode) {
        if (this.arg !== oldNode) {
            throw new Error(`replace: assert failed in ${this.constructor.name}`);
        }
        this.arg = newNode;
    }

}

// Paired delimiters live in ./lean/paired.js and register themselves in `Lean.classes`.

export class LeanBinary extends LeanArgs {
    static { this.register(); }

    static input_priority = 47;

    get pathToken() {
        return jsonHead(this.func);
    }

    /**
     * @param {Lean} lhs
     * @param {Lean} rhs
     * @param {number} indent
     * @param {number} level
     */
    constructor(lhs, rhs, indent, level) {
        const lead = lhs?.pendingOpLead;
        super([lhs, rhs], indent, level);
        // `lhs\n    ≤ rhs` — the operator was parsed on the continuation line.
        // `pendingOpLead` is that line's column. Later binaries that wrap this
        // node must not take the column; it belongs to the operator that opened
        // the line. Printing `≤` after `lhs` would end the `calc` first.
        if (typeof lead === 'number') {
            this.opLeadIndent = lead;
            delete lhs.pendingOpLead;
        }
    }

    get lhs() {
        return this.args[0];
    }

    set lhs(v) {
        this.args[0] = v;
        if (v) v.parent = this;
    }

    get rhs() {
        return this.args[1];
    }

    set rhs(v) {
        this.args[1] = v;
        if (v) v.parent = this;
    }

    insert_if(caret) {
        if (this instanceof L.LeanArgsIndented && caret instanceof L.LeanCaret) {
            const last = this.args[this.args.length - 1];
            if (last === caret) return caret.parent.insert_ite(caret);
            if (this.parent && typeof this.parent.insert_if === 'function') return this.parent.insert_if(caret);
            throw new Error(`insert_if is unexpected for ${this.constructor.name}`);
        }
        if (this.rhs === caret || (this.rhs != null && leanSubtreeContains(this.rhs, caret))) {
            return caret.parent.insert_ite(caret);
        }
        if (this.parent && typeof this.parent.insert_if === 'function') return this.parent.insert_if(caret);
        throw new Error(`insert_if is unexpected for ${this.constructor.name}`);
    }

    insert_tactic(caret, func) {
        // consider the case where `arg` is a tactic within (LeanColon/LeanAdd):
        // (h : arg x + arg y ∈ Ioc (-Real.pi) Real.pi) :
        return this.insert_word(caret, func);
    }

    toJSON(ctx = { leaves: new Map() }) {
        return { [this.pathToken]: [this.lhs.toJSON(ctx), this.rhs.toJSON(ctx)] };
    }

    latexFormat() {
        return `{%s} ${this.command} {%s}`;
    }

    sep() {
        return this.rhs instanceof L.LeanStatements ? '\n' : ' ';
    }

    insert_newline(caret, newline_count, indent, next) {
        if (this.parent instanceof L.LeanTactic && indent > this.indent) {
            return this.parent.push_args_indented(indent, newline_count, false);
        }
        if (this.parent) return this.parent.insert_newline(this, newline_count, indent, next);
    }

    /** Source-code operator token; derived from token2classname reverse lookup. */
    get operator() {
        const name = this.constructor.name;
        const pair = Object.entries(token2classname).find(([, cls]) => cls === name);
        return pair ? pair[0] : null;
    }

    /**
     * Join `op` to its operands. A leading operator (`lhs\n    op rhs`) is the
     * first token of the continuation line, at `opLeadIndent`.
     * @param {string} op
     */
    opJoin(op) {
        if (typeof this.opLeadIndent === 'number') {
            const lead = `%s\n${' '.repeat(this.opLeadIndent)}${op}`;
            // `lhs\n    =ᶠ[…] \n    rhs` — the right operand starts after the operator line.
            return this.sep() === '\n' ? `${lead}\n%s` : `${lead} %s`;
        }
        return `%s ${op}${this.sep()}%s`;
    }

    /** String format using operator token. */
    strFormat() {
        const op = this.operator;
        if (op == null) return super.strFormat();
        return this.opJoin(op);
    }
}
