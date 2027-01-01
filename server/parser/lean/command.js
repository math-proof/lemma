/**
 * Top-level commands (`LeanCommand`, `import` / `open` / `set_option` / `namespace`).
 *
 * `append` records SQL text. `open` may render as `open scoped`.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { LeanUnary } from './abstract.js';
import { Lean } from './base.js';

const L = Lean.classes;

/** Top-level commands (`import` / `open` / `set_option` / `namespace`): `stack_priority` 27 except `namespace` (inherits unary 47). */
export class LeanCommand extends LeanUnary {
    static { this.register(); }

    /**
     * @param {string|Lean} arg command body, or the accessibility when built by
     *   `push_accessibility` (`public import` → `('public', caret, indent, level)`).
     */
    constructor(arg, indent, level, parent = null) {
        if (typeof arg === 'string') {
            const accessibility = arg;
            arg = indent;
            indent = level;
            level = arg instanceof L.Lean ? arg.level : 0;
            super(arg, indent, level, parent);
            this.kwargs.accessibility = accessibility;
            return;
        }
        super(arg, indent, level, parent);
        // A command keyword (plain `import`, `open`, …) has no explicit accessibility modifier;
        // `accessibility` still reads `public` as the semantic default.
    }

    get accessibility() {
        return this.kwargs.accessibility ?? 'public';
    }

    get command() {
        const accessibility = this.kwargs.accessibility;
        return accessibility == null ? this.operator : `${accessibility} ${this.operator}`;
    }

    is_indented() {
        return false;
    }

    toJSON() {
        return { [this.pathToken]: this.arg.toJSON() };
    }

    latexFormat() {
        return `${this.command} %s`;
    }

    strFormat() {
        return `${this.command} %s`;
    }
}

/**
 * A command that opens a scope closed by a matching `end` (`namespace` / `section`).
 * These are keyword blocks, not punctuation pairs, so this extends `LeanCommand`
 * rather than `LeanPairedGroup`: the body stays a flat list of sibling commands and
 * `LeanEnd` closes the nearest open block. `blockKind` is the opening keyword.
 */
export class LeanScopedBlock extends LeanCommand {
    static { this.register(); }

    /** True: this command opens a scope that a later `end` closes. */
    get opensScope() {
        return true;
    }

    /** The opening keyword (`'namespace'` / `'section'`). */
    get blockKind() {
        return this.operator;
    }
}

/** `import %s` (`public import %s` when the accessibility is not `public`). */
export class LeanImport extends LeanCommand {
    static { this.register(); }

    get stack_priority() {
        return 27;
    }
    get operator() {
        return 'import';
    }

    append(func, type) {
        if (typeof func !== 'string') {
            throw new Error(`append is unexpected for ${this.constructor.name}`);
        }
        const Ctor = L[func];
        const level = this.arg.level;
        const c = new L.LeanCaret(this.indent, level);
        this.arg = new Ctor(c, this.indent, level);
        return c;
    }

    push_attr(caret) {
        if (caret === this.arg) {
            const $new = new L.LeanCaret(this.indent, caret.level);
            this.arg = new L.LeanProperty(this.arg, $new, this.indent, caret.level);
            return $new;
        }
        throw new Error(`push_attr is unexpected for ${this.constructor.name}`);
    }
}

export class LeanOpen extends LeanCommand {
    static { this.register(); }

    get localCommand() {
        return this.local && this.args.length > 1 ? this.args.at(-1) : null;
    }

    echo() {
        this.localCommand?.echo();
    }

    strFormat() {
        if (!this.local) return super.strFormat();
        let format = super.strFormat() + ' in';
        let line = this.localLine;
        for (const node of this.args.slice(1)) {
            const gap = Math.max(0, node.line - line);
            format += gap ? '\n'.repeat(gap) + '%s' : ' %s';
            line = node.line + Math.max(0, node.height - 1);
        }
        return format;
    }

    toJSON() {
        if (!this.localCommand) return super.toJSON();
        return { OpenIn: [super.toJSON(), this.localCommand.toJSON()] };
    }

    get stack_priority() {
        return 27;
    }
    get operator() {
        return this.scoped ? 'open scoped' : 'open';
    }

    append(func, type) {
        if (typeof func !== 'string') {
            throw new Error(`append is unexpected for ${this.constructor.name}`);
        }
        const Ctor = L[func];
        const level = this.arg.level;
        const c = new L.LeanCaret(this.indent, level);
        this.arg = new Ctor(c, this.indent, level);
        return c;
    }

    push_attr(caret) {
        if (caret === this.arg) {
            const $new = new L.LeanCaret(this.indent, caret.level);
            this.arg = new L.LeanProperty(this.arg, $new, this.indent, caret.level);
            return $new;
        }
        throw new Error(`push_attr is unexpected for ${this.constructor.name}`);
    }
}

/** `attribute [...] target ...`: top-level attribute command. */
export class LeanAttribute extends LeanCommand {
    static { this.register(); }

    get stack_priority() {
        return 27;
    }

    get operator() {
        return 'attribute';
    }

    get localCommand() {
        return this.local && this.args.length > 1 ? this.args.at(-1) : null;
    }

    echo() {
        this.localCommand?.echo();
    }

    strFormat() {
        if (!this.local) return super.strFormat();
        let format = super.strFormat() + ' in';
        let line = this.localLine;
        for (const node of this.args.slice(1)) {
            const gap = Math.max(0, node.line - line);
            format += gap ? '\n'.repeat(gap) + '%s' : ' %s';
            line = node.line + Math.max(0, node.height - 1);
        }
        return format;
    }

    latexFormat() {
        if (!this.localCommand) return super.latexFormat();
        return `${this.command} %s in %s`;
    }

    insert_left(caret, func, prevToken = '') {
        if (func === 'LeanBracket' && caret === this.arg && !(this.arg instanceof L.LeanAttributeList)) {
            const inner = new L.LeanCaret(caret.indent, caret.level);
            const list = new L.LeanAttributeList(inner, caret.indent, caret.level);
            this.replace(caret, list);
            return inner;
        }
        return super.insert_left(caret, func, prevToken);
    }

    get attributeList() {
        const arg = this.arg;
        if (arg instanceof L.LeanAttributeList) return arg;
        if (arg instanceof L.LeanArgsSpaceSeparated)
            return arg.args.find((a) => a instanceof L.LeanAttributeList) ?? null;
        return null;
    }

    get targetNames() {
        const arg = this.arg;
        const list = this.attributeList;
        let nodes = [];
        if (arg instanceof L.LeanArgsSpaceSeparated)
            nodes = arg.args.filter((a) => a !== list);
        else if (arg && !(arg instanceof L.LeanAttributeList))
            nodes = [arg];
        return nodes
            .filter((a) => a && !(a instanceof L.LeanCaret))
            .map((a) => String(a).trim())
            .filter((s) => s.length > 0);
    }

    toJSON(ctx = { leaves: new Map() }) {
        const body = {
            [this.pathToken]: {
                attributes: this.attributeList?.attributeItems ?? [],
                targets: this.targetNames,
            },
        };
        if (!this.localCommand) return body;
        return { AttributeIn: [body, this.localCommand.toJSON(ctx)] };
    }
}

/** `set_option %s`. */
export class LeanSetOption extends LeanCommand {
    static { this.register(); }

    get stack_priority() {
        return 27;
    }
    get operator() {
        return 'set_option';
    }

    get pathToken() {
        return 'Set_option';
    }

    append(func, type) {
        if (typeof func !== 'string') {
            // A word token can reach the option body (set_option ... in followed by a
            // declaration built from bare words); let the enclosing module place it.
            return this.parent.append(func, type);
        }
        const Ctor = L[func];
        const level = this.arg.level;
        const c = new L.LeanCaret(this.indent, level);
        this.arg = new Ctor(c, this.indent, level);
        return c;
    }

    echo() {
        const {arg} = this;
        if (arg instanceof L.LeanArgsSpaceSeparated && arg.args.length === 2) {
            const {args} = arg;
            if (args[0] instanceof L.LeanToken && args[1] instanceof L.LeanToken && args[0].text === 'maxHeartbeats') {
                args[1].text = String(parseInt(String(args[1].text), 10) * 5);
            }
        }
    }

    push_attr(caret) {
        if (caret === this.arg) {
            const $new = new L.LeanCaret(this.indent, caret.level);
            this.arg = new L.LeanProperty(this.arg, $new, this.indent, caret.level);
            return $new;
        }
        throw new Error(`push_attr is unexpected for ${this.constructor.name}`);
    }
}

/** `namespace %s`. */
export class LeanNamespace extends LeanScopedBlock {
    static { this.register(); }

    get operator() {
        return 'namespace';
    }
}

/** `section` / `noncomputable section` / named `section Foo`.
 *  Accessibility modifiers (`noncomputable`, `partial`, `unsafe`, ...) are legal on sections
 *  in Lean; `push_accessibility` constructs via `(accessibility, caret, indent, level)`.
 */
export class LeanSection extends LeanScopedBlock {
    static { this.register(); }

    /**
     * @param {string|import('./base.js').Lean} accessibility
     * @param {import('./base.js').Lean|number} [arg]
     * @param {number} [indent]
     * @param {number} [level]
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(accessibility, arg, indent, level, parent = null) {
        // append: new Ctor(caret, indent, level) — plain `section`, no explicit modifier
        // push_accessibility: new Ctor(accessibility, caret, indent, level)
        if (level === null || level === undefined) {
            indent = arg;
            arg = accessibility;
            accessibility = undefined;
            level = arg instanceof L.Lean ? arg.level : 0;
        }
        super(arg, indent, level, parent);
        this.kwargs.accessibility = accessibility;
    }

    /** `public` is the semantic default for a section, explicit or not. */
    get accessibility() {
        return this.kwargs.accessibility ?? 'public';
    }

    set accessibility(v) {
        this.kwargs.accessibility = v;
    }

    get stack_priority() {
        return 27;
    }

    get operator() {
        return 'section';
    }

    strFormat() {
        const acc = this.kwargs.accessibility == null ? '' : `${this.kwargs.accessibility} `;
        if (this.arg instanceof L.LeanCaret) return `${acc}${this.operator}%s`;
        return `${acc}${this.operator} %s`;
    }

    latexFormat() {
        return this.strFormat();
    }
}


/** `end %s`. The old parse consumed `end` and left the name as a stray command. */
export class LeanEnd extends LeanCommand {
    static { this.register(); }

    get operator() {
        return 'end';
    }
}
