/**
 * Abstract Lean AST node (`Lean`).
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import {
    findInnermostOpenLeanAbsAncestor,
    isIdentContinueToken,
    leanInfixContinue,
    leanInsertComma,
    strStmt,
    token2classname,
} from './utility.js';
import { IndentedNode } from '../node.js';
import { tactics } from '../../../client/js/lean-tactics.js';

/** Signature binder names per declaration node, computed on first lookup. */
const declarationBindersCache = new WeakMap();

/** `toJSON` head names are Title-cased (`le`→`Le`, `sum`→`Sum`, `fun`→`Fun`). */
export function jsonHead(name) {
    const s = String(name || '');
    return s ? s.charAt(0).toUpperCase() + s.slice(1) : s;
}

/** Compound declaration keywords need a capital at each word boundary. */
function declClassName(keyword) {
    if (keyword === 'macro_rules') return 'LeanMacroRules';
    if (keyword === 'elab_rules') return 'LeanElabRules';
    if (keyword === 'set_option') return 'LeanSetOption';
    return capClassName(keyword);
}
/**
 * Whether a keyword token sits where a top-level declaration starts: at a
 * module caret or after a closed `@[…]` attribute. Context-sensitive keywords
 * such as `prefix` are also valid identifiers/fields elsewhere
 * (`Hist.prefix`, `(prefix : Nat)`).
 */
function isDeclarationKeywordPosition(node) {
    const L = Lean.classes;
    return (
        (node instanceof L.LeanCaret && node.parent instanceof L.LeanModule) ||
        (node instanceof L.LeanBracket && node.is_closed && node.parent instanceof L.LeanDecorator)
    );
}
/**
 * Capitalize a tactic/local keyword into its CamelCase AST class name
 * (`have` → `LeanHave`, `let` → `LeanLet`). Used by dispatch sites that build
 * a class name from the parsed token at runtime.
 */
function capClassName(keyword) {
    return 'Lean' + keyword.charAt(0).toUpperCase() + keyword.slice(1);
}

/** Render a `toJSON` tree as `Head(child)(child)`, skipping the empty slots. */
function fingerprintFormat(json) {
    if (json == null || json === '') return '';
    if (typeof json === 'string') return json;
    if (Array.isArray(json)) return json.map(fingerprintFormat).join('');
    const head = Object.keys(json)[0];
    const children = json[head];
    if (!Array.isArray(children)) return head;
    return head + children.map((c) => {
        const s = fingerprintFormat(c);
        return s === '' ? '' : `(${s})`;
    }).join('');
}

/** JavaScript `\s` code points that are not CR or LF. CR and LF are line breaks. */
function isInlineSpace(code) {
    return code === 9 || code === 11 || code === 12 || code === 32
        || code === 0xa0 || code === 0xfeff || code === 0x1680
        || code === 0x2028 || code === 0x2029 || code === 0x202f || code === 0x205f || code === 0x3000
        || (code >= 0x2000 && code <= 0x200a);
}

/**
 * Content-line span of a literal, as break indexes.
 * `first`/`last` are the break counts of the first and last non-whitespace
 * character. A CR+LF pair is one break.
 */
function textLineSpan(text) {
    const n = text.length;
    let breaks = 0;
    let first = null;
    let last = null;
    for (let i = 0; i < n; i++) {
        const code = text.charCodeAt(i);
        if (code === 13) {
            breaks++;
            if (i + 1 < n && text.charCodeAt(i + 1) === 10) i++;
            continue;
        }
        if (code === 10) {
            breaks++;
            continue;
        }
        if (!isInlineSpace(code)) {
            if (first === null) first = breaks;
            last = breaks;
        }
    }
    return {
        breaks,
        first,
        last,
        leadingLF: n !== 0 && text.charCodeAt(0) === 10,
        trailingCR: n !== 0 && text.charCodeAt(n - 1) === 13,
        empty: n === 0,
    };
}

function appendLineSpan(span, suffix) {
    if (suffix.empty) return;
    // CR and LF can come from separate format literals or arguments.
    const offset = span.breaks - Number(span.trailingCR && suffix.leadingLF);
    if (suffix.first !== null) {
        span.first ??= offset + suffix.first;
        span.last = offset + suffix.last;
    }
    if (span.empty) span.leadingLF = suffix.leadingLF;
    span.breaks = offset + suffix.breaks;
    span.trailingCR = suffix.trailingCR;
    span.empty = false;
}

export class Lean extends IndentedNode {
    /**
     * A space-separated application that is a Get index, or one item of that
     * index's comma group. A slice colon there belongs around the application.
     */
    static isGetIndexApplication(node) {
        const inGet = (host, child) =>
            (host instanceof L.LeanGet && host.rhs === child) ||
            (host instanceof L.LeanGetElemQue && host.rhs === child) ||
            (host instanceof L.LeanGetElemQuote && host.args?.[1] === child);
        const host = node.parent;
        if (inGet(host, node)) return true;
        if (host instanceof L.LeanArgsCommaSeparated) {
            if (inGet(host.parent, host)) return true;
        }
        return false;
    }

    /**
     * Every registered Lean AST class, keyed by `cls.name`. Classes that are not base classes
     * of the referencing module are resolved at call time through `const L = Lean.classes;`,
     * so the import graph follows the inheritance tree.
     */
    static classes = Object.create(null);

    /**
     * 1-based source line of the token currently being parsed, maintained by `LeanParser`.
     * Used to stamp freshly built nodes with their original source line (see `line`).
     * @type {number | null}
     */
    static currentLine = null;

    /** Greatest 1-based line stored on `node` or any node under it. */
    static lastSourceLine(node) {
        let max = -1;
        const walk = (n) => {
            if (!n || typeof n !== 'object') return;
            if (typeof n.line === 'number' && n.line > max) max = n.line;
            if (n.closingLine > max) max = n.closingLine;
            const args = n.args;
            if (!args) return;
            for (let i = 0; i < args.length; i++) walk(args[i]);
        };
        walk(node);
        return max;
    }

    /** Move stored coordinates on or after an insertion or removal. */
    static shiftLines(root, at, count, through = Infinity) {
        if (!root || !count || typeof at !== 'number') return;
        const visited = new Set();
        const walk = (node) => {
            if (!(node instanceof Lean) || visited.has(node)) return;
            visited.add(node);
            if (node.kwargs.line >= at && node.kwargs.line <= through) node.kwargs.line += count;
            if (node.closingLine >= at && node.closingLine <= through) node.closingLine += count;
            if (node._birthLine >= at && node._birthLine <= through) node._birthLine += count;
            if (typeof node.localLine === 'number' && node.localLine >= at && node.localLine <= through)
                node.localLine += count;
            for (const child of node.args || []) walk(child);
        };
        walk(root);
    }

    /**
     * Register `cls` (default: the class it is called on) under `cls.name`.
     * Use as `static { this.register(); }` in every subclass.
     * @template {Function} T
     * @param {T} [cls]
     * @returns {T}
     */
    static register(cls = this) {
        Lean.classes[cls.name] = cls;
        return cls;
    }

    static { this.register(); }

    constructor(indent, level, parent = null) {
        super(indent, parent);
        this.level = level;
        // Keywords and delimiters often have no LeanToken of their own.
        if (Lean.currentLine != null) this._birthLine = Lean.currentLine;
    }

    clone() {
        const copy = Object.create(Object.getPrototypeOf(this));
        Object.assign(copy, this);
        copy.kwargs = { ...this.kwargs };
        copy.parent = null;
        return copy;
    }

    get root() {
        return this.parent ? this.parent.root : null;
    }

    /** First leaf `LeanToken` in document order, or null. */
    firstToken() {
        const Token = Lean.classes.LeanToken;
        if (Token && this instanceof Token) return this;
        for (const arg of this.args || []) {
            const token = arg?.firstToken?.();
            if (token) return token;
        }
        return null;
    }

    /**
     * 1-based start line. A wrapper can start at its own keyword or delimiter,
     * or at an earlier child it wraps (for example the receiver of a projection).
     * Empty caret placeholders do not anchor their enclosing syntax.
     */
    get line() {
        if (this.kwargs.line != null) return this.kwargs.line;
        for (const arg of this.args || []) {
            if (arg instanceof Lean.classes.LeanCaret) continue;
            const line = arg?.line;
            if (line != null) {
                return this.constructor.lineStartsAtChild ? line : Math.min(this._birthLine ?? line, line);
            }
        }
        return this._birthLine;
    }

    set line(v) {
        this.kwargs.line = v;
    }

    /**
     * Rendered lines from the first non-whitespace line through the last.
     * `last - first + 1` on the break indexes from `lineSpan`.
     */
    get height() {
        const { first, last } = this.lineSpan();
        return first === null ? 0 : last - first + 1;
    }

    lineSpan() {
        const format = String(this.strFormat());
        const args = this.strArgs();
        // A nonempty indentation prefix separates a leading LF from a preceding CR.
        const span = textLineSpan(this.stringIndent() >= 1 ? ' ' : '');
        if (args.length === 0) {
            appendLineSpan(span, textLineSpan(format));
            return span;
        }
        let literalAt = 0;
        let index = 0;
        for (let i = 0; i < format.length; i++) {
            if (format.charCodeAt(i) !== 37) continue;
            const kind = format.charCodeAt(i + 1);
            if (kind !== 115 && kind !== 100) continue;
            appendLineSpan(span, textLineSpan(format.slice(literalAt, i)));
            const arg = args[index++];
            appendLineSpan(span, arg instanceof Lean ? arg.lineSpan() : textLineSpan(arg == null ? '' : String(arg)));
            literalAt = i + 2;
            i++;
        }
        appendLineSpan(span, textLineSpan(format.slice(literalAt)));
        return span;
    }

    /**
     * Zero-based source line (0 is the first line), for CodeMirror `{line, ch}` and
     * `source.split('\n')[i]` indexing. `line` stays 1-based for Lean diagnostics.
     */
    get line0() {
        const line = this.line;
        return line == null ? line : line - 1;
    }

    get stack_priority() {
        const c = /** @type {{ input_priority?: number }} */ (this.constructor);
        return typeof c.input_priority === 'number' ? c.input_priority : 100;
    }

    get pathToken() {
        const n = (this.constructor?.name || '').replace(/^Lean_?/, '');
        return n ? n.charAt(0).toUpperCase() + n.slice(1) : '';
    }

    /**
     * Structural fingerprint in `toJSON` shape, with free leaves named by first appearance
     * (`√a + b²` → `Add(Sqrt($1))(Square($2))`, `√a + a²` → `Add(Sqrt($1))(Square($1))`)
     * and bound variables as De Bruijn `?0`, `?1`, … (`?0` is the nearest binder).
     */
    get fingerprint() {
        return fingerprintFormat(this.toJSON({ leaves: new Map(), binders: [] }));
    }

    get level() {
        return this.kwargs.level ?? 0;
    }

    set level(v) {
        this.kwargs.level = v;
    }

    toString() {
        const format = this.strFormat();
        const args = this.strArgs();
        const inner =
            args.length === 0
                ? format
                : String(format).format(...args.map((a) => (a instanceof Lean ? String(a) : a)));
        return ' '.repeat(this.stringIndent()) + inner;
    }

    stringIndent() {
        // `is_indented` is overridden to false for operands of `≤` / `•`. A rhs
        // whose separator is a newline is still the first token of that line.
        const p = this.parent;
        const hanging =
            p instanceof L.LeanBinary &&
            p.rhs === this &&
            !(this instanceof L.LeanStatements) &&
            !(this instanceof L.LeanArgsNewLineSeparated) &&
            !(this instanceof L.LeanArgsIndented) &&
            p.sep() === '\n';
        return this.is_indented() || hanging ? this.indent : 0;
    }

    /**
     * Subclasses must override or inherit `toJSON` from a base that does (e.g. `LeanArgs`, `LeanUnary`, `LeanBinary`).
     * Direct `node.toJSON()` calls must not use optional chaining so missing implementations fail fast.
     */
    toJSON() {
        throw new Error(`${this.constructor.name}.toJSON() is not implemented`);
    }

    /**
     * Syntax tree as `{ head, args }`, not the fingerprint returned by `toJSON()`.
     * `head` is the constructor name. A leaf that stores source text, such as
     * `LeanToken`, uses that text as `head` so identifiers stay as written
     * instead of becoming `$1`, `$2`. Operator decorations (`superscript`,
     * `subscript`, `modifier`) are appended to the constructor name when set.
     * A missing child stays `null` so sibling positions do not shift.
     */
    toASTFeature() {
        const kids = this.args || [];
        const name = this.constructor.name;
        let head = name;
        if (
            typeof this.text === 'string' &&
            this.text.length > 0 &&
            kids.length === 0 &&
            (name === 'LeanToken' || (typeof this.is_comment === 'function' && this.is_comment()))
        ) {
            head = this.text;
        } else {
            const deco = [this.superscript, this.subscript, this.modifier]
                .filter((part) => part != null && part !== '')
                .map(String);
            if (deco.length) head = name + deco.join('');
        }
        const args = kids.map((child) => {
            if (child == null) return null;
            if (typeof child.toASTFeature === 'function') return child.toASTFeature();
            return child;
        });
        return { head, args };
    }

    append($new, type) {
        // Pass the incoming argument through unchanged. Passing `this`
        // here made `@[attr] theorem …` hand the whole attribute to the keyword handler.
        if (this.parent) return this.parent.append($new, type);
    }

    /** `hstack` rows stacked with `++` → rectangular block cells. */
    blockMatrixRows() {
        const rows = this.flattenAppend().map((n) => n.hstackBlocks());
        if (!rows.length || rows.some((r) => !r)) return null;
        const cols = rows[0].length;
        if (cols < 1 || rows.some((r) => r.length !== cols)) return null;
        return rows;
    }

    case_default() {
        return this;
    }

    echo() {}

    /** Flatten a `++` chain, peeling grouping parentheses. */
    flattenAppend() {
        const inner = this.peelParen();
        if (inner !== this) return inner.flattenAppend();
        return [this];
    }

    getEcho() {}

    /**
     * `A.hstack B` or `Tensor.hstack A B` → `[A, B]`.
     * Grouping parentheses dispatch to the inner node.
     * @returns {Lean[] | null}
     */
    hstackBlocks() {
        const inner = this.peelParen();
        if (inner !== this) return inner.hstackBlocks();
        return null;
    }

    insert(caret, func, type) {
        if (this.parent) return this.parent.insert(this, func, type);
    }

    insert_assign(caret) {
        // `true`: never take `LeanStatements`' structure-instance brace shortcut. The pre-registry
        // code passed a late-bound proxy here, which never compared equal to the real class
        // in `LeanStatements.push_binary`; the flag keeps that behavior.
        // `theorem t :\n    let := e` reuses the colon's caret as the anonymous
        // binder. That caret was opened on the colon line; the `:=` is on the
        // `let` line, which is the line the empty binder occupies.
        if (
            caret instanceof L.LeanCaret &&
            Lean.currentLine != null &&
            typeof caret.line === 'number' &&
            caret.line < Lean.currentLine
        )
            caret.line = Lean.currentLine;
        return caret.push_binary(L.LeanAssign, true);
    }

    insert_bar(caret, prevToken, next) {
        switch (next) {
            case ' ':
                if (prevToken === ' ') return caret.push_arithmetic('|');
                return this.push_right('LeanAbs');
            case ')':
                return this.push_right('LeanAbs');
            default:
                if (!next) return this.push_right('LeanAbs');
                {
                    const openAbs = findInnermostOpenLeanAbsAncestor(this, caret);
                    if (openAbs) return openAbs.insert_bar(caret, prevToken, next);
                    // `π[f |⏎ m]`: ` |` before a line break is the binary bar (as with ` | `), not an
                    // opening `|x|`; otherwise the echo joins the lines as `f |m` and Lean rejects it.
                    if (prevToken === ' ' && (next === '\n' || next === '\r')) return caret.push_arithmetic('|');
                }
                return this.insert_unary(caret, 'LeanAbs');
        }
    }

    insert_colon(caret) {
        // The anonymous `have : T` / `let : T := v` reuses the tactic's empty
        // argument as the colon's left operand. Anchor it where the colon is
        // parsed, otherwise it keeps the previous statement's line and the
        // echo line assertion sees an empty node on the wrong line.
        if (
            (this instanceof L.LeanHave || this instanceof L.LeanLet) &&
            caret instanceof L.LeanCaret && Lean.currentLine != null
        ) {
            caret.line = Lean.currentLine;
        }
        // `true`: never take `LeanStatements`' structure-instance brace shortcut. The pre-registry
        // code passed a late-bound proxy here, which never compared equal to the real class
        // in `LeanStatements.push_binary`; the flag keeps that behavior.
        return caret.push_binary(L.LeanColon, true);
    }

    insert_comma(caret) {
        if (this.parent) return this.parent.insert_comma(this);
    }

    insert_construct(caret) {
        return caret.push_binary(L.LeanCons);
    }

    insert_else(caret) {
        if (this.parent) return this.parent.insert_else(this);
    }

    insert_end(caret) {
        if (this.parent) return this.parent.insert_end(this);
    }

    insert_ite(caret) {
        if (caret instanceof L.LeanCaret) {
            this.replace(caret, new L.LeanIte([caret], caret.indent, caret.level));
            return caret;
        }
        const c = new L.LeanCaret(caret.indent, caret.level);
        const ite = new L.LeanIte([c], caret.indent, caret.level);
        if (this instanceof L.LeanArgsSpaceSeparated && this.args[this.args.length - 1] === caret) {
            this.push(ite);
            return c;
        }
        this.replace(caret, new L.LeanArgsSpaceSeparated([caret, ite], caret.indent, caret.level));
        return c;
    }

    insert_left(caret, func, prevToken = '') {
        return caret.push_left(func, prevToken);
    }

    insert_line_comment(caret, comment) {
        return caret.push_line_comment(comment);
    }

    insert_newline(_caret, newline_count, indent, next) {
        if (this.parent) return this.parent.insert_newline(this, newline_count, indent, next);
        throw new Error('insert_newline: no parent');
    }

    insert_only(caret) {
        if (this.parent) return this.parent.insert_only(caret);
    }

    insert_semicolon(caret) {
        if (this.parent) return this.parent.insert_semicolon(this);
    }

    insert_sequential_tactic_combinator(caret, prevToken, nextToken) {
        if (this.parent) return this.parent.insert_sequential_tactic_combinator(this, prevToken, nextToken);
    }

    insert_space(caret) {
        return caret;
    }

    insert_then(caret) {
        if (this.parent) return this.parent.insert_then(this);
    }

    insert_unary(self, funcName) {
        const parent = self.parent;
        const Ctor = L[funcName];
        let caret;
        let replacement;
        if (self instanceof L.LeanCaret) {
            caret = self;
            // A hole opened on an earlier line and reused as the operand (`⟨-, hq⟩`).
            if (Lean.currentLine != null && typeof caret.line === 'number' && caret.line < Lean.currentLine)
                caret.line = Lean.currentLine;
            replacement = new Ctor(caret, self.indent, self.level);
        } else if (self instanceof L.LeanArgsSpaceSeparated) {
            caret = new L.LeanCaret(self.indent, self.level);
            replacement = new Ctor(caret, self.indent, self.level);
            self.push(replacement);
            return caret;
        } else {
            caret = new L.LeanCaret(self.indent, self.level);
            replacement = new Ctor(caret, self.indent, self.level);
            replacement = new L.LeanArgsSpaceSeparated([self, replacement], self.indent, self.level);
        }
        parent.replace(self, replacement);
        return caret;
    }

    insert_word(caret, word) {
        return caret.push_token(word);
    }

    /**
     * Parse `termination_by` / `decreasing_by` as the declaration-value suffix.
     * At a dedented clause the current caret is usually a module-level caret after
     * `LeanDef.insert_newline` bubbled; equation-style declarations behave the same way.
     * Outside a declaration tail these words remain ordinary identifiers.
     */
    parseDeclarationSuffix(token, self) {
        if (!(this instanceof L.LeanCaret)) return this.parent.insert_word(this, token);
        // `Termination.suffix` starts with `ppDedent ppLine`: it is a new line,
        // never a keyword in an expression (`f termination_by …`) or a field
        // (`obj.termination_by`).
        let prev = self.start_idx - 1;
        while (prev >= 0 && self.tokens[prev] === ' ') prev--;
        if (self.tokens[prev] !== '\n' && self.tokens[prev] !== '\r')
            return this.parent.insert_word(this, token);
        const T = L.LeanTerminationBy;
        const D = L.LeanDecreasingBy;
        const S = L.LeanTerminationSuffix;
        if (!T || !D || !S) return this.parent.insert_word(this, token);

        let def = null;
        for (let p = this; p; p = p.parent) {
            if (p instanceof L.LeanDef) {
                def = p;
                break;
            }
            // `let rec` has its own termination suffix; do not attach it to the
            // enclosing top-level definition until let-rec suffixes are modeled.
            if (p instanceof L.LeanLet) break;
            if (p instanceof L.LeanModule) break;
        }
        const atModuleTail = this.parent instanceof L.LeanModule || this.parent instanceof L.LeanStatements;
        if (!def && atModuleTail) {
            const siblings = this.parent.args;
            let i = siblings.indexOf(this);
            if (i < 0) i = siblings.length;
            for (i--; i >= 0; i--) {
                const prev = siblings[i];
                if (prev instanceof L.LeanCaret || prev?.is_comment?.()) continue;
                if (prev instanceof L.LeanDef) def = prev;
                break;
            }
        }
        // The grammar's `ppDedent` is a pretty-printer instruction, not a
        // parser column check: real sources put the hint at column 0 or at the
        // body's indentation. Once the caret is inside a declaration, the
        // newline plus keyword identifies its suffix regardless of column.
        if (!def) return this.parent.insert_word(this, token);

        const isDecreasing = token === 'decreasing_by';
        let suffix = def.terminationSuffix;
        if (!suffix) {
            suffix = new S(def.indent, def.level);
            def.terminationSuffix = suffix;
        }
        if (isDecreasing ? suffix.decreasingBy : suffix.terminationBy)
            return this.parent.insert_word(this, token);

        // Detach the reusable caret from its old container. A unary still needs
        // an argument slot when the caret was directly its `arg`.
        const oldParent = this.parent;
        let blankCarets = 0;
        if (oldParent) {
            if (oldParent instanceof L.LeanUnary && oldParent.arg === this) {
                const replacement = new L.LeanCaret(this.indent, this.level);
                if (this.line != null) replacement.line = this.line;
                oldParent.arg = replacement;
            } else {
                const i = oldParent.args.indexOf(this);
                if (i >= 0) {
                    oldParent.args.splice(i, 1);
                    // Blank lines between the value and the suffix are separate
                    // module carets. Move that gap into the suffix's format.
                    if (atModuleTail) {
                        let j = i - 1;
                        while (j >= 0 && oldParent.args[j] instanceof L.LeanCaret) {
                            oldParent.args.splice(j, 1);
                            blankCarets++;
                            j--;
                        }
                    }
                }
            }
            this.parent = null;
        }
        // `insert_newline` can synthesize a column-0 caret after a clause
        // bubbles to the module. Recover the keyword's real source column from
        // the token stream so indented equation-style suffixes reprint exactly.
        let column = 0;
        for (let j = self.start_idx - 1; j >= 0 && self.tokens[j] !== '\n'; j--)
            column += self.tokens[j].length;
        this.indent = column;
        const blanks = this.leadingBlanks || 0;
        delete this.leadingBlanks;

        if (isDecreasing) {
            suffix.decreasingLeadingBlanks = blanks + blankCarets;
            const clause = new D(this, this.indent, def.level);
            suffix.decreasingBy = clause;
            return this;
        }

        suffix.leadingBlanks = blanks + blankCarets;
        const clause = new T(this, this.indent, def.level);
        suffix.terminationBy = clause;
        if (token === 'termination_by?') {
            clause.question = true;
            return this;
        }

        // Consume the optional `structural` and the leading `x y =>` binder list.
        // The identifiers are clause binders, not part of the measure term.
        const tokens = self.tokens;
        let i = self.start_idx + 1;
        const skipSpaces = () => {
            while (tokens[i] === ' ') i++;
        };
        skipSpaces();
        if (tokens[i] === 'structural') {
            clause.structural = true;
            self.start_idx = i;
            i++;
            skipSpaces();
        }
        // Look ahead to `=>` on the same line. Only a complete `x y =>` prefix
        // is metadata; a single `n` followed by an operator stays the measure.
        const names = [];
        let arrow = -1;
        while (i < tokens.length) {
            const t = tokens[i];
            // The tokenizer emits `=` and `>` separately; `parse` combines them.
            if (t === '=>' || (t === '=' && tokens[i + 1] === '>')) {
                if (names.length) arrow = t === '=>' ? i : i + 1;
                break;
            }
            // `fun x => body` is a lambda measure, not the clause's binder list.
            if (t === 'fun' || t == null || t === '\n' ||
                !(t === '_' || /^[\p{L}_][\p{L}\p{N}_'!?]*$/u.test(t))) break;
            names.push(t);
            i++;
            skipSpaces();
        }
        if (arrow >= 0) {
            clause.vars = names;
            // Skip both arrow tokens; the loop's own increment lands on the
            // space before the measure body.
            self.start_idx = arrow;
        }
        return this;
    }

    is_comment() {
        return false;
    }

    is_indented() {
        const p = this.parent;
        if (
            L.LeanArgsCommaSeparated.startsNewLine(this) ||
            p instanceof L.LeanArgsNewLineSeparated ||
            p instanceof L.LeanStatements ||
            L.LeanIte.branchIndented(this)
        ) return true;
        // `a ≤\n    b` / `x •\n    y`: the rhs is the first token of its line.
        // Newline-separated containers already indent their own children.
        if (
            p instanceof L.LeanBinary &&
            p.rhs === this &&
            !(this instanceof L.LeanStatements) &&
            !(this instanceof L.LeanArgsNewLineSeparated) &&
            !(this instanceof L.LeanArgsIndented) &&
            p.sep() === '\n'
        ) return true;
        return false;
    }

    isMatMulContext() {
        return false;
    }

    isMatMulOperand() {
        return this.parent != null && this.parent.isMatMulContext();
    }

    is_outsider() {
        return false;
    }

    isProp(_vars) {
        return false;
    }

    is_space_separated() {
        return false;
    }

    latexArgs(syntax) {
        return this.args.map((a) => a.toLatex(syntax));
    }

    latexFormat() {
        return this.strFormat();
    }

    matrixLatexArgs(syntax) {
        const rows = this.matrixLatexSpec();
        if (!rows) return null;
        const L = Lean.classes;
        // flattenAppend peels a grouping parenthesis, so the cell can be the inner
        // `(V : Matrix …)` whose parent is that parenthesis rather than `++`.
        // Render the outer factor: it is in expression position and drops the cast.
        const factor = (cell) => {
            let n = cell;
            while (n.parent instanceof L.LeanParenthesis && !n.parent.latexParenRequired())
                n = n.parent;
            return n;
        };
        return rows.flat().map((cell) => {
            const n = factor(cell);
            if (n instanceof L.LeanParenthesis && n.isLatexArgAscription()) {
                // A whole matrix cell already delimits the fraction.
                const value = L.LeanParenthesis.peelNestedTermAscription(n.latexContentArg().lhs);
                if (value instanceof L.LeanDiv) return value.toLatex(syntax);
                return n.toLatex(syntax);
            }
            return cell.peelParen().toLatex(syntax);
        });
    }

    /**
     * Block matrix (`hstack` / `hstack ++ hstack`), a typed `++`, or a stacked
     * vector next to `@`.
     *
     * `++` of matrix blocks uses the source casts (still present on the AST;
     * LaTeX omits them). Matching column types are a row append: one bmatrix
     * column. Matching row types are a column append: one bmatrix row.
     * A transpose swaps the cast's axes, so `Kᵀ ++ Kᵀ` sits side by side while
     * `V ++ V` stacks. `@` alone must not decide the axis — the key append is
     * inside `@` and is a column append.
     * @returns {Lean[][] | null}
     */
    matrixLatexSpec() {
        const rows = this.blockMatrixRows();
        if (rows) return rows;
        if (this.isMatMulOperand()) {
            const parts = this.flattenAppend();
            if (parts.length >= 2) return parts.map((p) => [p]);
        }
        return null;
    }

    /**
     * Axes of a matrix factor, after a trailing `ᵀ`.
     * A product takes its column type from the right factor (`softmax · V`
     * has the columns of `V`) and its row type from the left factor.
     * @returns {{ rows: string, cols: string } | null}
     */
    matrixAppendShape() {
        const L = Lean.classes;
        let n = this;
        let transposed = false;
        if (n instanceof L.LeanTranspose) {
            transposed = true;
            n = n.arg;
        }
        while (n instanceof L.LeanParenthesis && !(n.arg instanceof L.LeanColon))
            n = n.arg;
        if (n instanceof L.LeanParenthesis && n.arg instanceof L.LeanColon) {
            const axes = Lean.matrixTypeAxes(n.arg.rhs);
            if (!axes) return null;
            if (!transposed) return axes;
            return { rows: axes.cols, cols: axes.rows };
        }
        if (transposed) return null;
        if (n !== this) return n.matrixAppendShape();
        if (n instanceof L.LeanMul || n instanceof L.LeanMatMul) {
            const right = n.rhs?.matrixAppendShape();
            if (!right) return null;
            const left = n.lhs?.matrixAppendShape();
            const rows = left?.rows ?? String(n.lhs).replace(/\s+/g, ' ').trim();
            return { rows, cols: right.cols };
        }
        return null;
    }

    /**
     * Matrix application, `α ^ (r × c)` or legacy `α ^ [r, c]` → normalized axes.
     * Multiline casts are a `LeanStatements` around that application.
     * @returns {{ rows: string, cols: string } | null}
     */
    static matrixTypeAxes(typeNode) {
        const L = Lean.classes;
        let n = typeNode;
        for (let i = 0; i < 6 && n; i++) {
            if (n instanceof L.LeanStatements || n instanceof L.LeanParenthesis) {
                const kids = (n.args || [n.arg]).filter((a) =>
                    a && a.constructor?.name !== 'LeanLineComment' && a.constructor?.name !== 'LeanCaret'
                );
                if (kids.length !== 1) return null;
                n = kids[0];
                continue;
            }
            break;
        }
        const norm = (x) => String(x).replace(/\s+/g, ' ').trim();
        if (n instanceof L.LeanPow && n.rhs instanceof L.LeanParenthesis) {
            const axes = n.rhs.arg;
            if (!(axes instanceof L.Lean_times) || axes.superscript || axes.subscript ||
                axes.lhs instanceof L.Lean_times || axes.rhs instanceof L.Lean_times)
                return null;
            return { rows: norm(axes.lhs), cols: norm(axes.rhs) };
        }
        if (n instanceof L.LeanPow && n.rhs instanceof L.LeanBracket) {
            const br = n.rhs.arg;
            if (br instanceof L.LeanArgsCommaSeparated && br.args?.length === 2)
                return { rows: norm(br.args[0]), cols: norm(br.args[1]) };
            return null;
        }
        if (!(n instanceof L.LeanArgsSpaceSeparated)) return null;
        const args = n.args || [];
        if (!(args[0] instanceof L.LeanToken) || args[0].text !== 'Matrix' || args.length < 3)
            return null;
        return { rows: norm(args[1]), cols: norm(args[2]) };
    }

    static consumeBracketModifier(self) {
        const tokens = self.tokens;
        if (tokens[self.start_idx + 1] !== '[') return '';
        self.start_idx += 2; // skip `[`, point inside
        const startIdx = self.start_idx;
        let depth = 0;
        while (self.start_idx < tokens.length && (tokens[self.start_idx] !== ']' || depth > 0)) {
            if (tokens[self.start_idx] === '[') depth++;
            else if (tokens[self.start_idx] === ']') depth--;
            self.start_idx++;
        }
        const modifier = tokens.slice(startIdx, self.start_idx).join('');
        if (self.start_idx < tokens.length) self.start_idx++; // skip `]`
        self.start_idx--; // loop will increment
        return modifier;
    }

    /**
     * Bundled-hom / ring-equiv suffix after `→` / `≃`: `+`, `*`, or `+*`.
     * @param {{ tokens: string[], start_idx: number }} self
     * @returns {string} `''` / `'+'` / `'*'` / `'+*'`
     */
    static consumePlusStarSuffix(self) {
        const tokens = self.tokens;
        const sub = tokens[self.start_idx + 1];
        if (sub !== '+' && sub !== '*') return '';
        let suffix = sub;
        self.start_idx++;
        if (sub === '+' && tokens[self.start_idx + 1] === '*') {
            suffix = '+*';
            self.start_idx++;
        }
        return suffix;
    }

    /**
     * A single non-ASCII, non-whitespace token — a "unicode symbol" in source.
     * ASCII word chars (`\w`) and whitespace (incl. NBSP) are never symbols.
     * @param {string | undefined} tok
     */
    static isNonAsciiSymbol(tok) {
        if (typeof tok !== 'string' || tok.length !== 1) return false;
        return tok.charCodeAt(0) > 0x7f && !/\s/u.test(tok);
    }

    /** Lazily built set of unicode chars that must stay their own token (see `isUnicodeSpecial`). */
    static unicodeSpecial = null;

    /**
     * A unicode char `parse` handles as its own construct — an operator, delimiter,
     * big operator, quantifier, or postfix (`⁻`, `ˣ`, `²`, …). Such a char must not
     * be glued to a neighbour, or the switch would lose it (`x⁻¹` → `Inv x`, `αˣ` →
     * `Units α`). Covers the infix maps plus the remaining non-ASCII `case` labels.
     * @param {string | undefined} tok
     */
    static isUnicodeSpecial(tok) {
        if (!Lean.isNonAsciiSymbol(tok)) return false;
        if (Lean.unicodeSpecial == null) {
            const set = new Set();
            for (const k of Object.keys(token2classname)) if (k.length === 1 && k.charCodeAt(0) > 0x7f) set.add(k);
            for (const k of Object.keys(leanInfixContinue)) if (k.length === 1 && k.charCodeAt(0) > 0x7f) set.add(k);
            // non-ASCII `case` labels of `parse` that are not infix operators:
            for (const ch of '⦃⦄⟨⟩⌈⌉⌊⌋⟦⟧«»⟪⟫‹›←∀∃∑∏⋃⋂⨅⨆∫¬∂∇√∛∜↑⇑²³⁴ᵀᴴᶜ⁺ˣ⁻ᵥ·‖') set.add(ch);
            Lean.unicodeSpecial = set;
        }
        return Lean.unicodeSpecial.has(tok);
    }

    parseDoubleQuotes(token, self, interpolated) {
        const { tokens } = self;
        const count = tokens.length;
        const start = self.start_idx;
        const bodyStart = start + (interpolated ? 2 : 1);
        let end = bodyStart;
        let braceDepth = 0;
        let closed = false;
        while (end < count) {
            const next = tokens[end++];
            if (next === '\\') {
                end = Math.min(end + 1, count);
            } else if (next === '"' && braceDepth === 0) {
                closed = true;
                break;
            } else if (interpolated && next === '{') {
                if (braceDepth === 0 && tokens[end] === '{') end++;
                else braceDepth++;
            } else if (braceDepth > 0 && next === '}') {
                braceDepth--;
            }
        }
        const caret = this.parent.insert_unary(this, 'LeanDoubleQuotes');
        const group = caret.parent;
        group.prefix = interpolated ? token : '';
        group.arg = new L.LeanToken(tokens.slice(bodyStart, closed ? end - 1 : end).join(''), caret.indent, caret.level);
        if (closed) group.is_closed = true;
        self.start_idx = end - 1;
        return group;
    }

    isBracketedRelation(self) {
        const { tokens, start_idx: index } = self;
        return this instanceof L.LeanCaret && tokens[index - 1] === '[' && tokens[index + 1] === ']';
    }

    findOpenAttributeList() {
        const List = L.LeanAttributeList;
        if (!List) return null;
        for (let p = this; p; p = p.parent) {
            if (p instanceof List) return p.is_closed ? null : p;
        }
        return null;
    }

    parse(token, self) {
        const tokens = self.tokens;
        const count = tokens.length;
        // A field name such as s.partial is an identifier even when the
        // spelling would introduce a declaration or tactic on its own.
        if (this instanceof L.LeanCaret && this.parent instanceof L.LeanProperty &&
            this.parent.rhs === this && /^[A-Za-z_]/.test(token)) {
            while (isIdentContinueToken(tokens[self.start_idx + 1] ?? '')) token += tokens[++self.start_idx];
            return this.parent.insert_word(this, token);
        }
        if (this.findOpenAttributeList()) {
            if (token === '`') {
                let end = self.start_idx + 1;
                let word = '`';
                while (end < tokens.length && tokens[end] !== '`' && tokens[end] !== '\n') {
                    word += tokens[end];
                    end++;
                }
                if (end < tokens.length && tokens[end] === '`') {
                    word += '`';
                    self.start_idx = end;
                } else {
                    self.start_idx = end - 1;
                }
                return this.parent.insert_word(this, word);
            }
            if (token === '←') return this.parent.insert_word(this, token);
            if (/^[\p{L}\p{N}_]/u.test(token)) {
                let word = token;
                while (isIdentContinueToken(tokens[self.start_idx + 1])) {
                    self.start_idx++;
                    word += tokens[self.start_idx];
                }
                return this.parent.insert_word(this, word);
            }
        }

        if (token === 'do' && this instanceof L.LeanCaret && this.parent instanceof L.LeanRightarrow &&
            this.parent.rhs === this && this.parent.acceptsDo) {
            let next = self.start_idx + 1;
            while (tokens[next] === ' ') next++;
            const arrow = this.parent;
            arrow.rhs = new L.LeanDo(this, arrow.indent, this.level);
            if (tokens[next] !== '\n') arrow.rhs.startInline();
            return this;
        }
        switch (token) {
            case '"':
                return this.parseDoubleQuotes(token, self, false);
            case 'import':
            case 'namespace':
            case 'section':
            case 'end':
            case 'def':
            case 'abbrev':
            case 'alias':
            case 'theorem':
            case 'lemma':
            case 'set_option':
            case 'class':
            case 'macro':
            case 'syntax':
            case 'structure':
            case 'notation':
            case 'inductive':
            case 'initialize':
            case 'macro_rules':
            case 'elab_rules':
                return this.append(declClassName(token), 'delspec');
            case 'instance':
                // Inside @[local instance], instance is an attribute name.
                for (let p = this; p && !(p instanceof L.LeanModule); p = p.parent) {
                    if (p instanceof L.LeanBracket && p.parent instanceof L.LeanDecorator && !p.is_closed)
                        return this.parent.insert_word(this, token);
                }
                return this.append(declClassName(token), 'delspec');
            case 'infixr':
            case 'infixl':
            case 'infix':
            case 'prefix':
            case 'postfix':
            case 'attribute': {
                const asPropertyField = self.parseKeywordAsPropertyField(this, token);
                if (asPropertyField) return asPropertyField;
                if (isDeclarationKeywordPosition(this))
                    return this.append(declClassName(token), 'delspec');
                return this.parent.insert_word(this, token);
            }
            case 'open': {
                let i = self.start_idx + 1;
                while (tokens[i] === ' ') i++;
                if (tokens[i] === 'scoped') {
                    self.start_idx = i; // loop ++ skips `scoped`
                    const caret = this.append('LeanOpen', 'delspec');
                    let p = caret;
                    while (p && !(p instanceof L.LeanOpen)) p = p.parent;
                    if (p instanceof L.LeanOpen) p.scoped = true;
                    return caret;
                }
                return this.append('LeanOpen', 'delspec');
            }
            case 'fun':
            case 'match': {
                const asPropertyField = self.parseKeywordAsPropertyField(this, token);
                if (asPropertyField) return asPropertyField;
                return this.append(capClassName(token), 'expr');
            }
            case 'haveI':
            case 'letI': {
                // same tree as `have` / `let`; the node remembers the instance variant so it echoes `haveI` / `letI`
                const asPropertyField = self.parseKeywordAsPropertyField(this, token);
                if (asPropertyField) return asPropertyField;
                const caret = this.append(capClassName(token.slice(0, -1)), 'tactic');
                let p = caret;
                while (p && !(p instanceof L.LeanLet)) p = p.parent;
                if (p instanceof L.LeanLet) p.inst = true;
                return caret;
            }
            case 'set':
                // `lemma set` — keyword is the declaration name, not a tactic.
                if (this instanceof L.LeanCaret && this.parent instanceof L.LeanDef)
                    return this.parent.insert_word(this, token);
            case 'have':
            case 'replace':
            case 'let':
            case 'show': {
                const asPropertyField = self.parseKeywordAsPropertyField(this, token);
                if (asPropertyField) return asPropertyField;
                if (token === 'let' && this.parent instanceof L.LeanIte && this.parent.if === this)
                    return this.parent.insert_word(this, token);
                const caret = this.append(capClassName(token), 'tactic');
                // In `(let x := …` the keyword starts after the opening delimiter.
                // Its column, not the line indentation, anchors the term body.
                if (token === 'let' && caret.parent instanceof L.LeanLet &&
                    caret.parent.parent instanceof L.LeanParenthesis) {
                    let column = 0;
                    for (let j = self.start_idx - 1; j >= 0 && tokens[j] !== '\n'; j--)
                        column += [...tokens[j]].length;
                    caret.parent.letColumn = column;
                }
                return caret;
            }
            case 'lim': {
                const asPropertyField = self.parseKeywordAsPropertyField(this, token);
                if (asPropertyField) return asPropertyField;
                return this.append(`Lean_${token}`, 'operator');
            }
            case 'meta':
            case 'local': {
                // A local declaration can start a command or follow `@[…]`.
                // `local notation` still follows the ordinary word path.
                let i = self.start_idx + 1;
                while (tokens[i] === ' ') i++;
                const decl = tokens[i];
                if (
                    decl === 'instance' || decl === 'lemma' || decl === 'theorem' ||
                    decl === 'def' || decl === 'abbrev' ||
                    decl === 'infixr' || decl === 'infixl' || decl === 'infix' ||
                    decl === 'prefix' || decl === 'postfix'
                ) {
                    if (isDeclarationKeywordPosition(this)) {
                        self.start_idx = i;
                        return this.push_accessibility(declClassName(decl), token);
                    }
                }
                return this.parent.insert_word(this, token);
            }
            case 'public':
            case 'private':
            case 'protected':
                while (tokens[++self.start_idx] === ' ');
                switch (tokens[self.start_idx]) {
                    case 'noncomputable':
                    case 'nonrec':
                    case 'partial':
                    case 'unsafe':
                    // `public meta import …` / `public meta section`: `meta` is a
                    // module-system modifier, not the declaration class.
                    case 'meta':
                        token += ` ${tokens[self.start_idx]}`;
                        self.start_idx++;
                        while (tokens[++self.start_idx] === ' ');
                }
                return this.push_accessibility(declClassName(tokens[self.start_idx]), token);
            case 'scoped':
            case 'noncomputable':
            case 'nonrec':
            case 'partial':
            case 'unsafe':
                while (tokens[++self.start_idx] === ' ');
                return this.push_accessibility(declClassName(tokens[self.start_idx]), token);
            case 'termination_by':
            case 'termination_by?':
            case 'decreasing_by':
                return this.parseDeclarationSuffix(token, self);
            case ' ':
                return this.parent.insert_space(this);
            case '\t':
                throw new Error('Tab is not allowed in Lean');
            case '\r':
                console.warn('Carriage return is not allowed in Lean');
                break;
            case '\n': {
                let j = 0;
                let newline_count = 1;
                let indent = 0;
                while (true) {
                    indent = 0;
                    while (tokens[self.start_idx + ++j] === ' ') ++indent;
                    if (tokens[self.start_idx + j] !== '\n') break;
                    ++newline_count;
                }
                const firstIndent = indent;
                let k = j;
                while (
                    self.start_idx + k + 1 < count &&
                    tokens[self.start_idx + k] === '-' &&
                    tokens[self.start_idx + k + 1] === '-'
                ) {
                    while (tokens[self.start_idx + ++k] !== '\n');
                    while (tokens[self.start_idx + k] === '\n') {
                        indent = 0;
                        while (tokens[self.start_idx + ++k] === ' ') ++indent;
                    }
                }
                let caret = null;
                if (
                    tokens[self.start_idx + k] === '|' &&
                    tokens[self.start_idx + k + 1] !== '|' &&
                    tokens[self.start_idx + k + 1] !== '>'
                ) {
                    caret = L.LeanDeclarationEquations.findAlternativeCaret(this.parent, indent);
                    caret ??= L.LeanFun.findAlternativeCaret(this.parent, indent, newline_count);
                    caret ??= L.LeanTactic.findFirstAlternativeCaret(this.parent, indent, newline_count);
                    if (!caret && k === j) caret = L.LeanDef.openEquations(this.parent, indent, newline_count);
                }
                if (!caret && tokens[self.start_idx + k] === '∂' && indent > 0)
                    caret = L.Lean_int.continueMeasure(this, indent);
                if (!caret && tokens[self.start_idx + k] === '_' && indent > 0)
                    caret = L.LeanCalc.continueStep(this, newline_count, indent);
                if (
                    !caret &&
                    indent > 0 &&
                    tokens[self.start_idx + k] === '<' &&
                    tokens[self.start_idx + k + 1] === ';' &&
                    tokens[self.start_idx + k + 2] === '>'
                )
                    caret = L.LeanTactic.continueSequentialTacticCombinator(this, indent);
                // `rw […]\n  at h` — `at` continues the tactic. A fresh statement
                // caret would let `at` climb to an outer `have`.
                if (!caret && indent > 0 && tokens[self.start_idx + k] === 'at')
                    caret = L.LeanTactic.continueAt(this, indent, newline_count);
                // `show T\n    from p` — `from` closes the show. A continuation
                // caret under the shown term stays empty and reprints before `from`.
                if (!caret && indent > 0 && tokens[self.start_idx + k] === 'from')
                    caret = L.LeanShow.continueFrom(this, indent, newline_count);
                if (!caret && k === j && tokens[self.start_idx + j] === ')') {
                    for (let group = this.parent; group; group = group.parent) {
                        if (!(group instanceof L.LeanPairedGroup)) continue;
                        if (group instanceof L.LeanParenthesis && group.arg instanceof L.LeanArgsIndented) {
                            group.closingBreak = '\n'.repeat(newline_count) + ' '.repeat(indent);
                            caret = this;
                        }
                        break;
                    }
                }
                if (!caret)
                    caret = this.parent.insert_newline(this, newline_count, indent, tokens[self.start_idx + k]);
                // Lookahead skips comments to determine the block's indentation.
                // Keep the actual column of each standalone comment in a do block.
                if (k !== j && caret instanceof L.LeanCaret && caret.parent?.parent instanceof L.LeanDo)
                    caret.indent = firstIndent;
                self.start_idx += j - 1;
                console.assert(caret != null);
                return caret;
            }
            case '.':
                if (tokens[self.start_idx + 1] === '.') {
                    self.start_idx++;
                    return this.push_binary(L.LeanUpto);
                }
                if (
                    this instanceof L.LeanCaret &&
                    (this.parent instanceof L.LeanStatements || this.parent instanceof L.LeanSequentialTacticCombinator)
                )
                    return this.parent.insert_unary(this, 'LeanTacticBlock');
                // `integral_fintype .of_finite` / `(.inl x)` — leading-dot identifier (dot notation on the
                // expected type) is a separate argument, never a field access on the previous term.
                if (
                    /^[\s(\[⟨,]$/u.test(tokens[self.start_idx - 1] ?? '') &&
                    /^[A-Za-z]/.test(tokens[self.start_idx + 1] ?? '')
                ) {
                    let word = '.';
                    while (isIdentContinueToken(tokens[self.start_idx + 1] ?? '')) word += tokens[++self.start_idx];
                    return this.parent.insert_word(this, word);
                }
                // `X⁻¹.data` / `Aᵀ.det` — the caret sits on the postfix operand; the field
                // access applies to the whole postfix term.
                if (
                    this.parent instanceof L.LeanUnaryArithmeticPost &&
                    this.parent.arg === this &&
                    tokens[self.start_idx - 1] === [...this.parent.operator].pop()
                )
                    return this.parent.push_binary(L.LeanProperty);
                return this.push_binary(L.LeanProperty);
            case 'is': {
                const asPropertyField = self.parseKeywordAsPropertyField(this, token);
                if (asPropertyField) return asPropertyField;
                let p = this;
                while (p && p.parent) {
                    const par = p.parent;
                    if (
                        par instanceof L.LeanImport ||
                        par instanceof L.LeanOpen ||
                        par instanceof L.LeanSetOption ||
                        par instanceof L.LeanAttribute ||
                        par instanceof L.LeanNamespace ||
                        par instanceof L.LeanSection ||
                        par instanceof L.LeanDef ||
                        par instanceof L.LeanTheorem ||
                        par instanceof L.LeanLemma ||
                        par instanceof L.LeanDecorator
                    )
                        return this.parent.insert_word(this, token);
                    p = p.parent;
                }
                const sp = tokens[self.start_idx + 1];
                const not =
                    self.start_idx + 2 < count &&
                    typeof sp === 'string' &&
                    sp.isspace() &&
                    tokens[self.start_idx + 2].toLowerCase() === 'not';
                if (not) self.start_idx += 2;
                return this.push_binary(not ? L.LeanIsNot : L.LeanIs);
            }
            case '(':
                // `C(α, β)` is one notation. A space before `(` stays an application.
                return this.parent.insert_left(this, 'LeanParenthesis', self.start_idx ? tokens[self.start_idx - 1] : '');
            case ')':
                return this.parent.push_right('LeanParenthesis');
            case '[':
                return this.parent.insert_left(this, 'LeanBracket', self.start_idx ? tokens[self.start_idx - 1] : '');
            case ']': {
                const node = this.parent.push_right('LeanBracket');
                if (node instanceof L.LeanNot && node.isBracketNotation) {
                    const bracket = node.arg instanceof L.LeanBracket ? node.arg : node.arg.arg;
                    bracket.closingLine = Lean.currentLine;
                    bracket.trailingSpace ??= L.LeanBracket.withLeadingSpace(self).slice(0, -1);
                }
                return node;
            }
            case '{':
                return this.parent.insert_left(this, 'LeanBrace');
            case '⦃':
                return this.parent.insert_left(this, 'LeanStrictImplicit');
            case '⦄':
                return this.parent.push_right('LeanStrictImplicit');
            case '}':
                return this.parent.push_right('LeanBrace');
            case '⟨':
                return this.parent.insert_left(this, 'LeanAngleBracket');
            case '⟩':
                return this.parent.push_right('LeanAngleBracket');
            case '⌈':
                return this.parent.insert_left(this, 'LeanCeil');
            case '⌉': {
                const node = this.parent.push_right('LeanCeil');
                // `⌈x⌉₊` — `Nat.ceil`
                if (tokens[self.start_idx + 1] === '₊' && node instanceof L.LeanCeil) {
                    self.start_idx++;
                    node.nat = true;
                }
                return node;
            }
            case '⌊':
                return this.parent.insert_left(this, 'LeanFloor');
            case '⌋': {
                const node = this.parent.push_right('LeanFloor');
                // `⌊x⌋₊` — `Nat.floor`
                if (tokens[self.start_idx + 1] === '₊' && node instanceof L.LeanFloor) {
                    self.start_idx++;
                    node.nat = true;
                }
                return node;
            }
            case '⟦':
                return this.parent.insert_left(this, 'LeanWhiteSquareBracket', self.start_idx ? tokens[self.start_idx - 1] : '');
            case '⟧':
                return this.parent.push_right('LeanWhiteSquareBracket');
            case '«': {
                // Guillemet names are Lean identifiers; lexer splits latex (`\`, `{`, …).
                // Glue raw inner text into one token so latexFormat can emit KaTeX as-is
                // (musical notes, `\sf{w}`, etc.) — same idea as py Symbol latex.
                const t = tokens;
                const i = self.start_idx;
                let j = i + 1;
                while (j < t.length && t[j] !== '»' && t[j] !== '\n') j++;
                if (j < t.length && t[j] === '»') {
                    const inner = t.slice(i + 1, j).join('');
                    self.start_idx = j;
                    const caret = this.parent.insert_left(this, 'LeanDoubleAngleQuotation');
                    const tok = caret.push_token(inner);
                    return tok.parent.push_right('LeanDoubleAngleQuotation');
                }
                return this.parent.insert_left(this, 'LeanDoubleAngleQuotation');
            }
            case '»':
                return this.parent.push_right('LeanDoubleAngleQuotation');
            case '⟪':
                return this.parent.insert_left(this, 'LeanInner');
            case '⟫': {
                const node = this.parent.push_right('LeanInner');
                // `⟪x, y⟫_ℝ` — Mathlib inner-product notation with its scalar field
                if (node instanceof L.LeanInner) {
                    if (tokens[self.start_idx + 1] === '_' && /^[ℝℂ𝕜]$/u.test(tokens[self.start_idx + 2] ?? '')) {
                        node.field = '_' + tokens[self.start_idx + 2];
                        self.start_idx += 2;
                    } else if (/^_[ℝℂ𝕜]$/u.test(tokens[self.start_idx + 1] ?? '')) {
                        node.field = tokens[++self.start_idx];
                    }
                }
                return node;
            }
            case '‹':
                return this.parent.insert_left(this, 'LeanSingleAngleQuotation');
            case '›':
                return this.parent.push_right('LeanSingleAngleQuotation');
            case '?':
                if (this instanceof L.LeanParenthesis && tokens[self.start_idx - 1] === ')' &&
                    L.LeanSyntax.containsAtom(this))
                    return this.push_post_unary('LeanSyntaxOptional');
                if (this instanceof L.LeanGet) {
                    const parent = this.parent;
                    const [lhs, rhs] = this.args;
                    const newNode = new L.LeanGetElemQue(lhs, rhs, this.indent, this.level);
                    parent.replace(this, newNode);
                    return newNode;
                }
                // Keep the hole spelling intact, including anonymous ?_ and Unicode names.
                if (L.LeanToken.isHoleName(tokens[self.start_idx + 1] ?? '')) {
                    while (isIdentContinueToken(tokens[self.start_idx + 1] ?? '')) token += tokens[++self.start_idx];
                }
                return this.parent.insert_word(this, token);
            case '<':
            case '>':
                if (this.isBracketedRelation(self)) return this.parent.insert_word(this, token);
                if (tokens[self.start_idx + 1] === '=') {
                    self.start_idx++;
                    const Ctor = L[token2classname[token + '=']];
                    const caret = this.push_binary(Ctor);
                    if (caret?.parent instanceof Ctor) caret.parent.isAscii = true;
                    return caret;
                }
                if (token === '<' && tokens[self.start_idx + 1] === '|') {
                    self.start_idx++;
                    return this.push_arithmetic('<|');
                }
                if (token === '<' && tokens[self.start_idx + 1] === ';' && tokens[self.start_idx + 2] === '>') {
                    let p = self.start_idx - 1;
                    while (p >= 0 && tokens[p] === ' ') --p;
                    const prevToken = tokens[p];
                    p = self.start_idx + 3;
                    while (p < tokens.length && tokens[p] === ' ') ++p;
                    const nextToken = tokens[p];
                    self.start_idx += 2;
                    return this.parent.insert_sequential_tactic_combinator(this, prevToken, nextToken);
                }
                if (tokens[self.start_idx + 1] === token && tokens[self.start_idx + 2] === token) {
                    self.start_idx += 2;
                    token = token.repeat(3);
                }
                return this.push_arithmetic(token);
            case '≤':
            case '≥': {
                if (this.isBracketedRelation(self)) return this.parent.insert_word(this, token);
                // `≤ᵐ[μ]` / `≥ᶠ[l]` — optional unicode superscript + optional [modifier], like `=ᵐ[μ]`.
                const Ctor = token === '≤' ? L.Lean_le : L.Lean_ge;
                let superscript = '';
                let modifier = '';
                const sup = tokens[self.start_idx + 1];
                if (sup === 'ᵐ' || sup === 'ᶠ') {
                    superscript = sup;
                    self.start_idx++;
                    if (tokens[self.start_idx + 1] === '[') {
                        self.start_idx += 2;
                        const startIdx = self.start_idx;
                        let depth = 0;
                        while (self.start_idx < tokens.length && (tokens[self.start_idx] !== ']' || depth > 0)) {
                            if (tokens[self.start_idx] === '[') depth++;
                            else if (tokens[self.start_idx] === ']') depth--;
                            self.start_idx++;
                        }
                        modifier = tokens.slice(startIdx, self.start_idx).join('');
                        if (self.start_idx < tokens.length) self.start_idx++;
                        self.start_idx--;
                    }
                }
                const caret = this.push_binary(Ctor);
                if (superscript) {
                    let p = caret;
                    while (p && !(p instanceof Ctor)) p = p.parent;
                    if (p) {
                        p.superscript = superscript;
                        p.modifier = modifier;
                    }
                }
                return caret;
            }
            case '≪':
                return this.push_binary(L.Lean_ll);
            case '≫':
                return this.push_binary(L.Lean_gg);
            case '⟂': {
                // `⟂ᵢ[π]` / `⟂ᵢ[𝕡]` — independence; optional unicode subscript + optional
                // bracketed measure (echo only; elided in LaTeX), same shape as `→ₗ[ℝ]`.
                let subscript = '';
                let modifier = '';
                const sub = tokens[self.start_idx + 1];
                if (sub && L.LeanToken.subscript[sub] !== undefined) {
                    subscript = sub;
                    self.start_idx++; // consume subscript
                    if (tokens[self.start_idx + 1] === '[') {
                        self.start_idx += 2; // skip `[`, point inside
                        const startIdx = self.start_idx;
                        while (self.start_idx < tokens.length && tokens[self.start_idx] !== ']')
                            self.start_idx++;
                        modifier = tokens.slice(startIdx, self.start_idx).join('');
                        if (self.start_idx < tokens.length) self.start_idx++; // skip `]`
                        self.start_idx--; // loop will increment
                    }
                }
                const caret = this.push_binary(L.Lean_perp);
                let p = caret;
                while (p && !(p instanceof L.Lean_perp)) p = p.parent;
                if (p) {
                    p.subscript = subscript;
                    p.modifier = modifier;
                }
                return caret;
            }
            case '∼': {
                // `x ∼[π] μ` — HasLaw / Distributed. Bracketed measure required by
                // `notation:50 x:51 " ∼[" π:0 "] " μ:52 => HasLaw x μ π`.
                // Bare `∼` (no `[`) stays a token; `≃` (U+2243) remains Lean_simeq.
                let modifier = '';
                if (tokens[self.start_idx + 1] === '[') {
                    self.start_idx += 2; // skip `[`, point inside
                    const startIdx = self.start_idx;
                    while (self.start_idx < tokens.length && tokens[self.start_idx] !== ']')
                        self.start_idx++;
                    modifier = tokens.slice(startIdx, self.start_idx).join('');
                    if (self.start_idx < tokens.length) self.start_idx++; // skip `]`
                    self.start_idx--; // loop will increment
                    const caret = this.push_binary(L.LeanDistributed);
                    let p = caret;
                    while (p && !(p instanceof L.LeanDistributed)) p = p.parent;
                    if (p) p.modifier = modifier;
                    return caret;
                }
                return this.parent.insert_word(this, token);
            }
            case '=':
                if (tokens[self.start_idx + 1] === '>') {
                    self.start_idx++;
                    if (this.parent instanceof L.LeanAt && this.parent.parent instanceof L.LeanTactic) {
                        const newCaret = new L.LeanCaret(this.indent, this.level);
                        this.parent.parent.push(newCaret);
                        return newCaret.push_binary(L.LeanRightarrow);
                    }
                    return this.push_binary(L.LeanRightarrow);
                }
                if (tokens[self.start_idx + 1] === '=') {
                    self.start_idx++;
                    return this.push_binary(L.LeanBEq);
                }
                {
                    // Polymorphic `=` / `=ᵐ` / `=ᵐ[ν]` — optional unicode superscript + optional [modifier].
                    let superscript = '';
                    let modifier = '';
                    const sup = tokens[self.start_idx + 1];
                    if (sup && L.LeanToken.supscript[sup] !== undefined) {
                        superscript = sup;
                        self.start_idx++; // consume superscript
                        if (tokens[self.start_idx + 1] === '[') {
                            self.start_idx += 2; // skip `[`, point inside
                            const startIdx = self.start_idx;
                            while (self.start_idx < tokens.length && tokens[self.start_idx] !== ']')
                                self.start_idx++;
                            modifier = tokens.slice(startIdx, self.start_idx).join('');
                            if (self.start_idx < tokens.length) self.start_idx++; // skip `]`
                            self.start_idx--; // loop will increment
                        }
                    }
                    const caret = this.push_binary(L.LeanEq);
                    let p = caret;
                    while (p && !(p instanceof L.LeanEq)) p = p.parent;
                    if (p) {
                        p.superscript = superscript;
                        p.modifier = modifier;
                    }
                    return caret;
                }
            case '!':
                if (tokens[self.start_idx + 1] === '"' && L.LeanSyntax.containsAtom(this))
                    return this.parseDoubleQuotes(token, self, true);
                if (tokens[self.start_idx + 1] === '=') {
                    self.start_idx++;
                    return this.push_arithmetic('!=');
                }
                {
                    // Mathlib `![a, b]` (`Matrix.vecCons`) and `!![a, b; c, d]` (matrix notation).
                    // `![` / `!![` is one token: not postfix factorial, and the brackets are not
                    // GetElem (`{{K}\ {!}}_{ψ, φ}`). A space before `[` (`n ! [i]`) stays factorial.
                    const n1 = tokens[self.start_idx + 1];
                    const n2 = tokens[self.start_idx + 2];
                    if (n1 === '[' || n2 === '[' && (n1 === '!' || /^[₀-₉]$/u.test(n1))) {
                        self.start_idx += n1 === '[' ? 1 : 2;
                        return this.openBangBracket(n1 === '[' ? '' : n1, self);
                    }
                }
                if (this instanceof L.LeanCaret) return this.parent.insert_unary(this, 'LeanNot');
                return this.push_post_unary('LeanFactorial');
            case ',': {
                const suffix = tokens[self.start_idx + 1];
                if (suffix === '+' || suffix === '*') {
                    const binding = this instanceof L.LeanColon ? this : this.parent;
                    if (binding?.macroBinder || L.LeanSyntax.containsAtom(this)) {
                        const {indent, level, parent} = this;
                        const Repeat = suffix === '+' ? L.LeanSyntaxMany1 : L.LeanSyntaxMany;
                        const sep = new Repeat(new L.LeanToken(',', indent, level), indent, level);
                        sep.tightLeft = true;
                        self.start_idx++;
                        // Keep both atoms inside the category of a named binder.
                        if (binding?.macroBinder) {
                            binding.rhs = new L.LeanArgsSpaceSeparated([binding.rhs, sep], indent, level);
                            return binding;
                        }
                        if (parent instanceof L.LeanArgsSpaceSeparated) parent.push(sep);
                        else parent.replace(this, new L.LeanArgsSpaceSeparated([this, sep], indent, level));
                        return sep;
                    }
                }
                return L.LeanBracket.afterSeparator(leanInsertComma(this), self);
            }
            case ':':
                if (tokens[self.start_idx + 1] === '=') {
                    self.start_idx++;
                    return this.parent.insert_assign(this);
                }
                if (tokens[self.start_idx + 1] === ':') {
                    self.start_idx++;
                    const caret = this.parent.insert_construct(this);
                    if (tokens[self.start_idx + 1] === 'ᵥ') {
                        self.start_idx++;
                        const node = caret && caret.parent;
                        if (node instanceof L.LeanCons) node.subscript = 'ᵥ';
                    }
                    return caret;
                }
                {
                    const tight = tokens[self.start_idx - 1] !== ' ' && tokens[self.start_idx + 1] !== ' ';
                    // In x:term:min the precedence belongs to the category term.
                    // The binder already occupies one slot in the production.
                    if (tight && this instanceof L.LeanColon && this.macroBinder &&
                        L.LeanColon.isPrecedenceToken(tokens[self.start_idx + 1])) {
                        const hole = new L.LeanCaret(this.indent, this.level);
                        this.rhs = new L.LeanColon(this.rhs, hole, this.indent, this.level);
                        return hole;
                    }
                    const hole = this.parent.insert_colon(this);
                    if (tight && hole?.parent instanceof L.LeanColon &&
                        (hole.parent.parent instanceof L.LeanMacro || (this instanceof L.LeanToken && this.text.startsWith('$'))) &&
                        !(hole.parent.lhs instanceof L.LeanCaret)) hole.parent.macroBinder = true;
                    return hole;
                }
            case ';':
                return L.LeanBracket.afterSeparator(this.parent.insert_semicolon(this), self);
            case '-':
                if (tokens[self.start_idx + 1] === '-') {
                    self.start_idx++;
                    let comment = '';
                    while (self.start_idx + 1 < count && tokens[++self.start_idx] !== '\n')
                        comment += tokens[self.start_idx];
                    self.start_idx--;
                    return this.parent.insert_line_comment(this, comment.trim());
                }
                // `rintro … -`: the clear pattern is a word; as binary minus a trailing `-` swallowed the next line.
                if (L.LeanTactic.isRintroPattern(this)) return L.LeanTactic.pushRintroClear(this, token);
                if (this instanceof L.LeanCaret) return this.parent.insert_unary(this, 'LeanNeg');
                return this.push_arithmetic(token);
            case '*':
                if (tokens[self.start_idx - 1] !== ' ' && !(this instanceof L.LeanCaret) && L.LeanSyntax.containsAtom(this))
                    return this.push_post_unary('LeanSyntaxMany');
                if (this instanceof L.LeanCaret) return this.parent.insert_word(this, token);
                if (this instanceof L.LeanToken && this.is_TypeStar() && (!self.start_idx || tokens[self.start_idx - 1] !== ' ')) {
                    this.text += '*';
                    return this;
                }
                {
                    const subscript = tokens[self.start_idx + 1] === 'ᵥ' ? 'ᵥ' : undefined;
                    if (subscript) self.start_idx++;
                    return this.push_arithmetic(token, subscript);
                }
            case '|': {
                const next = tokens[self.start_idx + 1];
                // A quotation category ends in a tight bar, e.g. `(binderIdent| $id:ident).
                if (this instanceof L.LeanToken && this.parent instanceof L.LeanParenthesis &&
                    tokens[self.start_idx - 2] === '(' && tokens[self.start_idx - 3] === '`' && next === ' ') {
                    this.text += '|';
                    return this;
                }
                if (next === '|') {
                    self.start_idx++;
                    if (tokens[self.start_idx + 1] === '|') {
                        self.start_idx++;
                        return this.push_binary(L.LeanBitwiseOr);
                    }
                    return this.push_binary(L.LeanLogicOr);
                }
                if (next === '>') {
                    self.start_idx++;
                    if (tokens[self.start_idx + 1] === '.') {
                        let i = self.start_idx - 2;
                        while (tokens[i] === ' ') i--;
                        if (tokens[i] === '\n') this.pendingOpLead = self.start_idx - i - 2;
                        self.start_idx++;
                        return this.push_arithmetic('|>.');
                    }
                    return this.push_post_unary('LeanPipeForward');
                }
                if (
                    tokens[self.start_idx - 1] === '[' &&
                    this instanceof L.LeanCaret &&
                    (this.parent instanceof L.LeanGet || this.parent instanceof L.LeanBracket)
                ) {
                    // `μ[|s]` — ProbabilityTheory `cond μ s`: the bar belongs to the bracket, never to `|x|`.
                    const parent = this.parent;
                    const bar = new L.LeanCondBar(this, this.indent, this.level);
                    parent.replace(this, bar);
                    bar.parent = parent;
                    return this;
                }
                if (!(this.parent instanceof L.LeanFun)) {
                    const matchFun = L.LeanFun.enclosingMatchLambda(this);
                    if (matchFun) return matchFun.appendArm(this);
                }
                return this.parent.insert_bar(this, self.start_idx ? tokens[self.start_idx - 1] : '', next);
            }
            case '&':
                if (tokens[self.start_idx + 1] === '&') {
                    self.start_idx++;
                    token += '&';
                    if (tokens[self.start_idx + 1] === '&') {
                        self.start_idx++;
                        token += '&';
                    }
                }
                return this.push_arithmetic(token);
            case "'":
                if (this instanceof L.LeanGet && tokens[self.start_idx - 1] === ']') {
                    const [lhs, rhs] = this.args;
                    const caret = new L.LeanCaret(this.indent, this.level);
                    this.parent.replace(this, new L.LeanGetElemQuote([lhs, rhs, caret], this.indent, this.level));
                    return caret;
                }
                const prevToken = tokens[self.start_idx - 1];
                while (isIdentContinueToken(tokens[self.start_idx + 1])) {
                    self.start_idx++;
                    token += tokens[self.start_idx];
                }
                if (this instanceof L.LeanCaret) return this.parent.insert_word(this, token);
                if (prevToken !== undefined && isIdentContinueToken(prevToken))
                    return this.push_quote(token);
                return this.push_token(token);
            case '+':
                if (this instanceof L.LeanCaret) return this.parent.insert_unary(this, 'LeanPlus');
                if (tokens[self.start_idx + 1] === '+') {
                    self.start_idx++;
                    token += '+';
                } else if (this instanceof L.LeanParenthesis && tokens[self.start_idx - 1] === ')' &&
                    L.LeanSyntax.containsAtom(this))
                    return this.push_post_unary('LeanSyntaxMany1');
                return this.push_arithmetic(token);
            case '^':
                if (tokens[self.start_idx + 1] === '^') {
                    self.start_idx++;
                    token += '^';
                    if (tokens[self.start_idx + 1] === '^') {
                        self.start_idx++;
                        token += '^';
                    }
                }
                return this.push_arithmetic(token);
            case '/':
                if (tokens[self.start_idx + 1] === '-') {
                    const commentLine = self.tokenLine?.[self.start_idx] ?? Lean.currentLine;
                    self.start_idx++;
                    let docstring = false;
                    if (tokens[self.start_idx + 1] === '-') {
                        docstring = true;
                        self.start_idx++;
                    }
                    let comment = '';
                    while (true) {
                        self.start_idx++;
                        if (tokens[self.start_idx] === '-' && tokens[self.start_idx + 1] === '/') {
                            self.start_idx++;
                            break;
                        }
                        comment += tokens[self.start_idx];
                    }
                    // An inline comment follows the current term. Leave the next
                    // newline for its enclosing declaration or selection.
                    if (!docstring && !(this instanceof L.LeanCaret)) {
                        const node = new L.LeanBlockComment(comment, this.indent, this.level);
                        node.line = commentLine;
                        this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, node], this.indent, this.level));
                        return node;
                    }
                    const ateNewline = tokens[self.start_idx + 1] === '\n' &&
                        !(this.parent?.parent instanceof L.LeanDo);
                    if (ateNewline) self.start_idx++;
                    return this.push_block_comment(comment, docstring, commentLine, ateNewline);
                }
                if (tokens[self.start_idx + 1] === '/') {
                    self.start_idx++;
                    return this.push_arithmetic('//');
                }
            case '↪': {
                const sub = tokens[self.start_idx + 1] === 'o' ? 'o' : '';
                if (sub) self.start_idx++;
                return this.push_arithmetic(token, sub);
            }
            case '→': {
                // `→ₗ[ℝ]` / `→L[ℝ]` / `→ₐ[R]` — (continuous) linear / algebra-hom arrow
                // with a subscript letter and an optional bracketed scalar-ring modifier.
                // Also bundled hom arrows `→+`, `→*`, `→+*` (no `[R]`).
                const sub = tokens[self.start_idx + 1];
                let subscript = '';
                let modifier = '';
                if (sub === 'ₗ' || sub === 'L' || sub === 'ₐ') {
                    subscript = sub;
                    self.start_idx++; // consume subscript
                    modifier = Lean.consumeBracketModifier(self);
                } else if (sub && L.LeanToken.subscript[sub] !== undefined) {
                    // `→₀` is `Finsupp` / `AddMonoidAlgebra`. A space stays `→ ₀`.
                    subscript = sub;
                    self.start_idx++;
                } else {
                    subscript = Lean.consumePlusStarSuffix(self);
                }
                const caret = this.push_arithmetic(token);
                if (subscript) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_rightarrow)) p = p.parent;
                    if (p) {
                        p.subscript = subscript;
                        p.modifier = modifier;
                    }
                }
                return caret;
            }
            case '⬝': {
                const caret = this.push_arithmetic(token);
                if (tokens[self.start_idx + 1] === 'ᵥ') {
                    self.start_idx++;
                    const node = caret && caret.parent;
                    if (node instanceof L.Lean_cdotp) node.subscript = 'ᵥ';
                }
                return caret;
            }
            case 'ᵥ':
                if (tokens[self.start_idx + 1] === '*') {
                    self.start_idx++; // consume `*`
                    // `ᵥ*ᵥ` (`termVecOuterProduct`, `infixl:73` =>
                    // `OuterProduct.outerProduct`, i.e. `Matrix.vecMulVec`): the
                    // glued trailing `ᵥ` belongs to the same operator. A space
                    // (`ᵥ* ᵥ`) stays the left-subscript `ᵥ*` followed by a word.
                    const outerProduct = tokens[self.start_idx + 1] === 'ᵥ';
                    if (outerProduct) self.start_idx++; // consume trailing `ᵥ`
                    const caret = this.push_arithmetic('*', 'ᵥ');
                    const node = caret && caret.parent;
                    if (node instanceof L.LeanMul) {
                        node.isLeftSubscript = true;
                        if (outerProduct) node.isOuterProduct = true;
                    }
                    return caret;
                }
                return this.parent.insert_word(this, token);
            case '×': {
                const nextTok = tokens[self.start_idx + 1];
                const sprod = nextTok === 'ˢ';
                const hasSub = nextTok === 'ₖ';
                if (sprod || hasSub) self.start_idx++;
                // `×` is `infixr:35` in Lean; `×ˢ` / `×ₖ` keep the old shape.
                const caret = this.push_arithmetic('×', undefined,
                    (sprod || hasSub) ? {} : { rightAssoc: true });
                if (sprod) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_times)) p = p.parent;
                    if (p) p.superscript = 'ˢ';
                }
                if (hasSub) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_times)) p = p.parent;
                    if (p) p.subscript = 'ₖ';
                }
                return caret;
            }
            case '⁄': {
                const caret = this.push_arithmetic(token);
                const op = caret.parent;
                if (op instanceof L.Lean_fracslash) {
                    op.leftSpace = tokens[self.start_idx - 1]?.match(/^[ \t]+$/)?.[0] ?? '';
                    op.rightSpace = tokens[self.start_idx + 1]?.match(/^[ \t]+$/)?.[0] ?? '';
                }
                return caret;
            }
            case '⊗': {
                // `a ⊗ᵒ b` — outer product matrix `(i,j) ↦ a i * b j` (LeanMatMul). Distinct from Mathlib `⊗ₜ`.
                // A space before `ᵒ` is not that operator.
                if (tokens[self.start_idx + 1] === 'ᵒ') {
                    self.start_idx++;
                    const caret = this.push_binary(L.LeanMatMul);
                    let p = caret;
                    while (p && !(p instanceof L.LeanMatMul)) p = p.parent;
                    if (p) p.superscript = 'ᵒ';
                    return caret;
                }
                // `μ ⊗ₘ κ` / `κ ⊗ₖ η` — measure / kernel product (subscript letter).
                // `M ⊗[R] N` / `x ⊗ₜ[R] y` / `x ⊗ₜ y` — Algebra.TensorProduct (optional `ₜ`, optional `[R]`).
                const sub = tokens[self.start_idx + 1];
                const hasSub = sub === 'ₘ' || sub === 'ₖ' || sub === 'ₜ';
                if (hasSub) self.start_idx++; // consume subscript
                const modifier = Lean.consumeBracketModifier(self);
                // tighter binding when subscripted or parameterized (`⊗[R]` / `⊗ₜ`)
                const caret = (hasSub || modifier) ? this.push_binary(L.Lean_otimes) : this.push_arithmetic(token);
                if (hasSub || modifier) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_otimes)) p = p.parent;
                    if (p) {
                        if (hasSub) p.subscript = sub;
                        p.modifier = modifier;
                    }
                }
                return caret;
            }
            case '∘': {
                // `∘ₘ` / `∘ₗ` — the subscript is part of the operator (`LinearMap.comp` is `∘ₗ`).
                const sub = tokens[self.start_idx + 1];
                const hasSub = !!(sub && L.LeanToken.subscript[sub] !== undefined);
                if (hasSub) self.start_idx++;
                const caret = this.push_arithmetic(token);
                if (hasSub) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_circ)) p = p.parent;
                    if (p) p.subscript = sub;
                }
                return caret;
            }
            case '%':
            case '•':
            case '⊙':
            case '⊕':
            case '⊖':
            case '⊘':
            case '⊚':
            case '⊛':
            case '⊜':
            case '⊝':
            case '⊞':
            case '⊟':
            case '⊠':
            case '⊡':
            case '∈':
            case '∉':
            case '▸':
            case '∪':
            case '∩':
            case '⊔':
            case '⊓':
            case '\\':
            case '⊆':
            case '⊇':
            case '⊂':
            case '⊃':
            case '↦':
            case '↔':
            case '∧':
            case '∨':
            case '≡':
            case '≢':
            case '≍':
            case '＝':
            case '≈':
            case '∣':
                return this.push_arithmetic(token);
            case '≠':
                return this.isBracketedRelation(self) ? this.parent.insert_word(this, token) : this.push_arithmetic(token);
            case '≃': {
                // `≃ᵐ`, `≃L[ℝ]` / `≃ₐ[R]` (AlgEquiv), `≃+` / `≃*` / `≃+*` (Add/Mul/RingEquiv).
                const ae = tokens[self.start_idx + 1] === 'ᵐ';
                if (ae) self.start_idx++;
                let subscript = '';
                let modifier = '';
                if (!ae) {
                    const sub = tokens[self.start_idx + 1];
                    // `≃ₗᵢ[ℝ]` is one notation: every unicode subscript before `[` stays on `≃`.
                    // A single `ₗ` would echo as `≃ₗ ᵢ[ℝ]`, which Lean rejects.
                    if (sub === 'L' || (sub && L.LeanToken.subscript[sub] !== undefined)) {
                        if (sub === 'L') {
                            subscript = 'L';
                            self.start_idx++;
                        } else {
                            while (L.LeanToken.subscript[tokens[self.start_idx + 1]] !== undefined)
                                subscript += tokens[++self.start_idx];
                        }
                        modifier = Lean.consumeBracketModifier(self);
                    } else {
                        subscript = Lean.consumePlusStarSuffix(self);
                    }
                }
                const caret = this.push_arithmetic('≃');
                if (ae) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_simeq)) p = p.parent;
                    if (p) p.superscript = 'ᵐ';
                }
                if (subscript) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_simeq)) p = p.parent;
                    if (p) {
                        p.subscript = subscript;
                        p.modifier = modifier;
                    }
                }
                return caret;
            }
            case '←':
                return this.parent.insert_unary(this, 'Lean_leftarrow');
            case '∀':
            case '∃': {
                // `∀ᵐ` / `∃ᵐ` — almost-everywhere quantifier; the modifier letter U+1D50
                // would otherwise be swallowed as an ordinary identifier inside the bound.
                // `∀ᶠ x in l, p` / `∃ᶠ x in l, p` — eventually / frequently along a filter.
                const sup = tokens[self.start_idx + 1];
                const ae = sup === 'ᵐ' || sup === 'ᶠ';
                if (ae) self.start_idx++;
                // `∃!` — unique existence; the `!` would otherwise parse as `‹! x›` (negation) in the bound.
                const uq = token === '∃' && tokens[self.start_idx + 1] === '!';
                if (uq) self.start_idx++;
                const caret = this.append(token === '∀' ? 'Lean_forall' : 'Lean_exists', 'operator');
                if (ae) {
                    let p = caret;
                    while (p && !(p instanceof L.LeanQuantifier)) p = p.parent;
                    if (p) p.superscript = sup;
                }
                if (uq) {
                    let p = caret;
                    while (p && !(p instanceof L.LeanQuantifier)) p = p.parent;
                    if (p) p.unique = true;
                }
                return caret;
            }
            case '∑': {
                // `∑ᶠ` is finsum. A space stays an ordinary sum followed by the letter.
                const finsum = tokens[self.start_idx + 1] === 'ᶠ';
                if (finsum) self.start_idx++;
                const caret = this.append('Lean_sum', 'operator');
                if (tokens[self.start_idx + 1] === "'") {
                    self.start_idx++;
                    let p = this;
                    while (p && !(p instanceof L.Lean_sum)) p = p.parent;
                    if (p) p.superscript = "'";
                }
                if (finsum) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_sum)) p = p.parent;
                    if (p) p.superscript = 'ᶠ';
                }
                return caret;
            }
            case '∏': {
                const finprod = tokens[self.start_idx + 1] === 'ᶠ';
                if (finprod) self.start_idx++;
                const caret = this.append('Lean_prod', 'operator');
                if (finprod) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_prod)) p = p.parent;
                    if (p) p.superscript = 'ᶠ';
                }
                return caret;
            }
            case '⋃':
                return this.append('Lean_bigcup', 'operator');
            case '⋂':
                return this.append('Lean_bigcap', 'operator');
            case '⨅':
                return this.append('LeanInf', 'operator');
            case '⨆':
                return this.append('LeanSup', 'operator');
            case '∫': {
                const neg = tokens[self.start_idx + 1] === '⁻';
                if (neg) self.start_idx++;
                const caret = this.append('Lean_int', 'operator');
                if (neg) {
                    let p = caret;
                    while (p && !(p instanceof L.Lean_int)) p = p.parent;
                    if (p) p.superscript = '⁻';
                }
                return caret;
            }
            case '¬':
                return this.parent.insert_unary(this, 'Lean_lnot');
            case '∂':
                return this.parent.insert_unary(this, 'Lean_partial');
            case '∇':
                return this.append('Lean_nabla', 'operator');
            case '~':
                return this.parent.insert_unary(this, 'LeanConj');
            case '√':
                return this.parent.insert_unary(this, 'Lean_sqrt');
            case '∛':
                return this.parent.insert_unary(this, 'LeanCubicRoot');
            case '∜':
                return this.parent.insert_unary(this, 'LeanQuarticRoot');
            case '↑':
                return this.parent.insert_unary(this, 'Lean_uparrow');
            case '⇑':
                return this.parent.insert_unary(this, 'LeanUparrow');
            case '²':
                return this.push_post_unary('LeanSquare');
            case '³':
                return this.push_post_unary('LeanCube');
            case '⁴':
                return this.push_post_unary('LeanTesseract');
            case 'ᵀ':
                return this.push_post_unary('LeanTranspose');
            case 'ᴴ':
                return this.push_post_unary('LeanAdjoint');
            case 'ᶜ':
                // Mathlib `postfix:1024 "ᶜ"` — set / lattice complement (`sᶜ` = `compl s`).
                // A space makes `ᶜ` its own word, as for `ˣ`.
                if (this instanceof L.LeanCaret || (self.start_idx && tokens[self.start_idx - 1] === ' '))
                    return this.parent.insert_word(this, token);
                return this.push_post_unary('LeanCompl');
            case '⁺':
                return this.push_post_unary('LeanPosPart');
            case 'ˣ':
                // Mathlib `postfix:1024 "ˣ"` (`αˣ`). A space makes `ˣ` its own identifier.
                if (this instanceof L.LeanCaret || (self.start_idx && tokens[self.start_idx - 1] === ' '))
                    return this.parent.insert_word(this, token);
                return this.push_post_unary('LeanUnits');
            case '⁻':
                if (tokens[self.start_idx + 1] === '¹') {
                    self.start_idx++;
                    if (tokens[self.start_idx + 1] === "'") {
                        self.start_idx++;
                        // Mathlib `infixl:80 " ⁻¹' "`: application binds tighter, so `s t ⁻¹' A` is `(s t) ⁻¹' A`.
                        // `Prod.snd ⁻¹' s` — lift off a trailing field token onto the whole property.
                        let target = this;
                        if (this.parent instanceof L.LeanProperty && this.parent.rhs === this && this instanceof L.LeanToken)
                            target = this.parent;
                        const app = target.parent;
                        if (app instanceof L.LeanArgsSpaceSeparated && app.args[app.args.length - 1] === target &&
                            app.args.filter((a) => !(a instanceof L.LeanCaret)).length >= 2)
                            return Lean.prototype.push_binary.call(app, L.LeanPreimage);
                        return target.push_binary(L.LeanPreimage);
                    }
                    // `max⁻¹` / `min⁻¹` are atomic argmax/argmin names (not Inv of `max`/`min`).
                    if (this instanceof L.LeanToken && (this.text === 'max' || this.text === 'min')) {
                        const word = `${this.text}⁻¹`;
                        const newTok = new L.LeanToken(word, this.indent, this.level);
                        this.parent.replace(this, newTok);
                        return newTok;
                    }
                    return this.push_post_unary('LeanInv');
                }
                return this.push_post_unary('LeanNegPart');
            case 'by':
            case 'using':
            case 'at':
            case 'with':
            case 'in':
            case 'generalizing':
            case 'MOD':
            case 'from': {
                const asPropertyField = self.parseKeywordAsPropertyField(this, token);
                if (asPropertyField) return asPropertyField;
                if (token === 'in') {
                    let open = this;
                    while (open.parent && !(open.parent instanceof L.LeanModule)) open = open.parent;
                    if ((open instanceof L.LeanOpen || open instanceof L.LeanAttribute) && !open.local) {
                        open.local = true;
                        open.localLine = self.tokenLine[self.start_idx];
                        let next = self.start_idx + 1;
                        while (tokens[next] === ' ') next++;
                        if (tokens[next] !== '\n' && tokens[next] !== '-') {
                            self.start_idx = next - 1;
                            const caret = new L.LeanCaret(open.indent, open.level);
                            open.parent.push(caret);
                            return caret;
                        }
                        return this;
                    }
                }
                if (token === 'in' && this.parent instanceof L.LeanArgsSpaceSeparated) {
                    const head = this.parent.args[0];
                    // `variable (R) in` / `omit [inst] in`: the keyword
                    // closes the command. A modifier `in` is dropped on reprint.
                    if (head instanceof L.LeanToken && (head.text === 'variable' || head.text === 'omit'))
                        return this.parent.insert_word(this, 'in');
                }
                return this.parent.insert(this, `Lean${token[0].toUpperCase() + token.slice(1)}`, 'modifier');
            }
            case 'where': {
                // `class/instance/def … where <body>`: split header from body.
                return this.push_binary(L.LeanWhere);
            }
            case 'calc': {
                const asPropertyField = self.parseKeywordAsPropertyField(this, token);
                if (asPropertyField) return asPropertyField;
                return this.parent.insert_calc(this);
            }
            case '·':
                if (this.parent instanceof L.LeanStatements || this.parent instanceof L.LeanSequentialTacticCombinator)
                    return this.parent.insert_unary(this, 'LeanTacticBlock');
                return this.parent.insert_word(this, token);
            case '@':
                if (this instanceof L.LeanCaret) {
                    // `@[` is an attribute; `@expr` is explicit argument application
                    let next = self.start_idx + 1;
                    while (tokens[next] === ' ') next++;
                    if (tokens[next] === '[') {
                        return this.parent.insert_unary(this, 'LeanDecorator');
                    }
                    // `@f` — explicit-argument marker glued to the identifier
                    if (/^[A-Za-z]/.test(tokens[self.start_idx + 1] ?? '')) {
                        let word = '@';
                        while (isIdentContinueToken(tokens[self.start_idx + 1] ?? '')) word += tokens[++self.start_idx];
                        return this.parent.insert_word(this, word);
                    }
                    return this.parent.insert_word(this, '@');
                }
                return this.parent.insert_word(this, '@');
            case 'end':
                return this.parent.insert_end(this);
            case 'only':
                // `<;> (simp only [h]; rfl)` — tactics inside `( … )` are plain words; `only` too.
                for (let p = this.parent; p; p = p.parent) {
                    if (p instanceof L.LeanTactic) break;
                    if (p instanceof L.LeanParenthesis) return this.parent.insert_word(this, token);
                }
                return this.parent.insert_only(this);
            case 'if': {
                let n = this.parent;
                while (n) {
                    if (typeof n.insert_if === 'function') {
                        const next = n.insert_if(this);
                        if (next !== undefined) return next;
                    }
                    n = n.parent;
                }
                throw new Error('insert_if is unexpected');
            }
            case 'then':
                return this.parent.insert_then(this);
            case 'else':
                return this.parent.insert_else(this);
            case '‖':
                if (this instanceof L.LeanCaret || (self.start_idx && tokens[self.start_idx - 1] === ' '))
                    return this.parent.insert_left(this, 'LeanNorm');
                {
                    // `‖x‖ₑ` is one notation. A following subscript belongs to the
                    // closing bar; a space-separated `ₑ` stays its own token.
                    const node = this.parent.push_right('LeanNorm');
                    const sub = tokens[self.start_idx + 1];
                    if (node instanceof L.LeanNorm && sub && L.LeanToken.subscript[sub] !== undefined) {
                        node.subscript = sub;
                        self.start_idx++;
                    }
                    return node;
                }
            case 's!':
            case 'm!':
                if (tokens[self.start_idx + 1] === '"') return this.parseDoubleQuotes(token, self, true);
                // Without an adjacent quote these are ordinary identifiers.
            default: {
                // `ℕ∞` (ENat) and any run of adjacent non-ASCII symbols with no space in
                // between glue into one token — unless a symbol is an operator/delimiter/
                // bigop/postfix that `parse` keeps separate (`a ≤ b` needs `≤`, `→ₗ` needs
                // `→`, `x⁻¹` needs `⁻¹`).
                if (Lean.isNonAsciiSymbol(token) && !Lean.isUnicodeSpecial(token)) {
                    while (Lean.isNonAsciiSymbol(tokens[self.start_idx + 1]) &&
                           !Lean.isUnicodeSpecial(tokens[self.start_idx + 1])) {
                        token += tokens[self.start_idx + 1];
                        self.start_idx++;
                    }
                }
                const tokenOrig = token;
                const index = tactics.binary_search(tokenOrig, (a, b) =>
                    a < b ? -1 : a > b ? 1 : 0
                );
                while (isIdentContinueToken(tokens[self.start_idx + 1])) {
                    self.start_idx++;
                    token += tokens[self.start_idx];
                }
                if (index < tactics.length && tactics[index] === tokenOrig && this instanceof L.LeanCaret)
                    return this.parent.insert_tactic(this, token);
                return this.parent.insert_word(this, token);
            }
        }
    }

    /** Default: leave the node as-is. Colon / `↑` / `(e : T)` override this. */
    peelLatexCoe() {
        return this;
    }

    /** Strip grouping parentheses (not `(e : T)` ascriptions). */
    peelParen() {
        return this;
    }

    /**
     * Peel pure grouping wrappers: parentheses and singleton space-separated
     * groups. Default leaves the node as-is; `LeanParenthesis` and singleton
     * `LeanArgsSpaceSeparated` override to recurse into their single child.
     */
    peelGroup() {
        return this;
    }

    /**
     * Head text of an application chain `Measure Ω` / `M.Measure Ω` -> its head
     * identifier (e.g. `Measure`, `M.Measure`); `null` if none can be extracted.
     */
    appHead() {
        const g = this.peelGroup();
        if (g instanceof L.LeanToken) return g.text;
        if (g instanceof L.LeanArgsSpaceSeparated && g.args.length >= 1) {
            const h = g.args[0];
            if (h instanceof L.LeanToken || h instanceof L.LeanProperty) return strStmt(h).trim();
        }
        return null;
    }

    /** True if this node's `appHead()` equals `name` or ends with `.<name>`. */
    headIs(name) {
        const h = this.appHead();
        return h === name || (h != null && h.endsWith('.' + name));
    }

    /**
     * The head symbol(s) of a random-variable term: the only tokens a random-variable (red) or
     * random-argument (magenta) colouring paints; indices and arguments stay black.
     * - `s` → `s`; an application `s t`, `s (t + 1)`, `f x y` → the head of `s` / `f`;
     * - a `GetElem` / slice `r[i]`, `r[t + 1:]` → the base `r`;
     * - `(x)` → the head of `x`; a tuple `(s t, a t)` → each component's head;
     * - an ascription `x : T` → the head of `x` (a type is never random);
     * - a lambda `fun (ω : Ω) (i : Fin t) ↦ s i ω` → its binder names and the head of its body;
     * - a big operator (`∑` / `∏` / `∫` / `∀`, …) → heads of the body only. The binder
     *   (`k` in `∑ k : Fin n, x k`, `∑ k < n, x k`, `∑ k ∈ Finset.univ, x k`) is an index,
     *   not a random variable;
     * - a qualified name / projection (`LeanProperty`) → none; a numeral → none;
     * - any other operator (`X + Y`) → the heads of its operands.
     * @param {unknown} x
     * @returns {Lean[]} `LeanToken`s
     */
    static headTokens(x) {
        const {LeanToken, LeanParenthesis, LeanArgsCommaSeparated, LeanArgsSpaceSeparated, LeanGet,
            LeanColon, LeanProperty, LeanFun, Lean_mapsto} = L;
        if (!x || typeof x !== 'object') return [];
        if (x instanceof LeanToken) return /^\d/.test(x.text) ? [] : [x];
        if (x instanceof LeanParenthesis) return Lean.headTokens(x.arg);
        if (x instanceof LeanArgsSpaceSeparated || x instanceof LeanGet) return Lean.headTokens(x.args[0]);
        if (x instanceof LeanColon) {
            // (n : Omega -> R) constant Pi cast used as HDiv scalar: not an RV head
            const ty = x.rhs?.peelGroup?.() ?? x.rhs;
            if (ty instanceof L.Lean_rightarrow) {
                const dom = ty.lhs?.peelGroup?.() ?? ty.lhs;
                if (dom instanceof LeanToken && (dom.text === 'Ω' || dom.text === 'Omega')) {
                    const cod = ty.rhs?.peelGroup?.() ?? ty.rhs;
                    if (!(cod instanceof L.Lean_rightarrow))
                        return [];
                }
            }
            return Lean.headTokens(x.lhs);
        }
        if (x instanceof LeanProperty) return [];
        if (x instanceof LeanFun) {
            const m = x.arg instanceof LeanColon ? x.arg.lhs : x.arg; // `fun x : T ↦ …` (`↦` inside `:`)
            if (m instanceof Lean_mapsto) {
                const binders = [];
                const go = (b) => {
                    b = b instanceof LeanParenthesis ? b.arg : b;
                    if (b instanceof LeanToken) binders.push(b);
                    else if (b instanceof LeanColon) go(b.lhs);
                    else if (b instanceof LeanArgsSpaceSeparated) b.args.forEach(go);
                };
                go(m.lhs);
                return [...binders, ...Lean.headTokens(m.rhs)];
            }
        }
        // Bound index (`k` in `∑ k : Fin n` / `∑ k < n` / `k ∈ s`) is not an RV head.
        // Walking `args` would paint that binder when the sum is the lhs of `∼` / `⟂ᵢ`.
        if (x instanceof L.LeanBigOperator)
            return x.scope ? Lean.headTokens(x.scope) : [];
        if (x instanceof LeanArgsCommaSeparated || Array.isArray(x.args))
            return x.args.flatMap((a) => Lean.headTokens(a));
        return [];
    }

    /**
     * Binder names introduced by the lhs of `↦` / `x : T` / `x in s`.
     * @param {unknown} node
     * @returns {string[]}
     * @protected
     */
    static _binderNames(node) {
        /** @type {string[]} */
        const names = [];
        const go = (x) => {
            const y = x.peelGroup();
            if (y instanceof L.LeanToken) names.push(y.text);
            else if (y instanceof L.LeanColon) go(y.lhs);
            else if (y instanceof L.LeanArgsSpaceSeparated) y.args.forEach(go);
            else if (y instanceof L.LeanDoubleAngleQuotation && y.boundValueLhs())
                names.push(strStmt(y.arg).trim());
        };
        go(node);
        return names;
    }

    /**
     * Binder names declared in the signature of the enclosing declaration.
     * A declaration's signature binders scope over its argument types, return
     * type, and body; `toJSON` consults them so a signature-bound variable
     * such as `{π : Measure Ω}` becomes a variable leaf instead of a constant
     * head (`π` → `Pi`).
     * @param {unknown} node
     * @returns {string[]} names in source order; empty outside declarations
     * @protected
     */
    static _declarationBinders(node) {
        const Def = L.LeanDef;
        let decl = node;
        while (decl && !(Def && decl instanceof Def)) decl = decl.parent;
        if (!decl) return [];
        const cached = declarationBindersCache.get(decl);
        if (cached) return cached;

        let header = decl.assignment;
        while (header) {
            if (header instanceof L.LeanAssign || header instanceof L.LeanWhere || header instanceof L.LeanColon)
                header = header.lhs;
            else if (header instanceof L.LeanDeclarationEquations)
                header = header.args[0];
            else break;
        }
        const names = [];
        const addBinder = (group) => {
            if (!(group.arg instanceof L.LeanColon)) return;
            for (const name of Lean._binderNames(group.arg.lhs)) {
                if (name && name !== '_') names.push(name);
            }
        };
        const visit = (x) => {
            if (!x || typeof x !== 'object') return;
            if (x instanceof L.LeanBrace || x instanceof L.LeanParenthesis || x instanceof L.LeanBracket) {
                addBinder(x);
                return;
            }
            if (x instanceof L.LeanArgsIndented) {
                visit(x.lhs);
                visit(x.rhs);
                return;
            }
            if (x instanceof L.LeanArgs) {
                for (const arg of x.args ?? []) visit(arg);
            }
        };
        visit(header);
        declarationBindersCache.set(decl, names);
        return names;
    }

    markRandomVarNames(rvNames, letBound = []) {
        /** @type {string[][]} */
        const localFrames = [];
        const isHidden = (name) =>
            letBound.includes(name) || localFrames.some((f) => f.includes(name));

        const clearBinderTokens = (node, names) => {
            const go = (x) => {
                if (!x || typeof x !== 'object') return;
                if (x instanceof L.LeanToken) {
                    if (names.includes(x.text)) {
                        delete x.kwargs.isRandomArgument;
                        delete x.kwargs.isRandomVariable;
                    }
                    return;
                }
                if (Array.isArray(x.args)) for (const k of x.args) go(k);
            };
            go(node);
        };
        const walk = (n) => {
            if (!n || typeof n !== 'object') return;
            if (n instanceof L.LeanDoubleAngleQuotation && n.boundValueLhs())
                return;
            if (n instanceof L.LeanToken) {
                if (isHidden(n.text)) {
                    delete n.kwargs.isRandomArgument;
                    delete n.kwargs.isRandomVariable;
                    return;
                }
                if (rvNames.has(n.text))
                    n.kwargs.isRandomVariable = true;
                return;
            }
            // `Measure.map x μ` — the mapped function is a random variable.
            // A bare receiver (`π.map x`, `μ.map f`) is not: those names can be
            // bound to anything. Other `.map`s (`X.map f`, `List.map f`, …) stay black.
            if (n instanceof L.LeanArgsSpaceSeparated) {
                const head = n.args[0];
                if (head instanceof L.LeanProperty && head.rhs instanceof L.LeanToken
                    && head.rhs.text === 'map'
                    && head.lhs instanceof L.LeanToken
                    && head.lhs.text === 'Measure') {
                    const rv = n.args[1];
                    if (rv instanceof L.LeanToken) rv.kwargs.isRandomVariable = true;
                }
            }
            if (n instanceof L.Lean_mapsto) {
                const names = Lean._binderNames(n.lhs);
                clearBinderTokens(n.lhs, names);
                localFrames.push(names);
                walk(n.rhs);
                localFrames.pop();
                return;
            }
            if (n instanceof L.LeanBigOperator) {
                const names = n.bound ? Lean._binderNames(n.bound) : [];
                const binderLhs = n.bound instanceof L.LeanColon ? n.bound.lhs : n.bound;
                if (binderLhs) clearBinderTokens(binderLhs, names);
                localFrames.push(names);
                // domain/type of the bound variable is outside its own scope
                if (n.bound instanceof L.LeanColon) walk(n.bound.rhs);
                if (n.scope) walk(n.scope);
                localFrames.pop();
                return;
            }
            if (n instanceof L.LeanLet) {
                // RHS is evaluated first; the name binds the continuation
                // (`let x := v; body`, body either inside this node or the next sibling).
                const a = n.arg;
                const bind = (lhs) => {
                    const names = Lean._binderNames(lhs);
                    clearBinderTokens(lhs, names);
                    letBound.push(...names);
                };
                if (a instanceof L.LeanAssign) {
                    if (a.lhs instanceof L.LeanColon) {
                        walk(a.lhs.rhs);
                        walk(a.rhs);
                        bind(a.lhs.lhs);
                    } else {
                        walk(a.rhs);
                        bind(a.lhs);
                    }
                } else if (a instanceof L.LeanColon && a.rhs instanceof L.LeanAssign) {
                    walk(a.rhs.rhs);
                    bind(a.rhs.lhs);
                }
                if (Array.isArray(n.args)) for (const k of n.args) if (k !== a) walk(k);
                return;
            }
            // `let x := v; body` — `x` covers the rest of this sequence only.
            if (n instanceof L.LeanSemicolon) {
                const mark = letBound.length;
                for (const k of n.args) walk(k);
                letBound.length = mark;
                return;
            }
            if (Array.isArray(n.args)) for (const k of n.args) walk(k);
        };
        walk(this);
    }

    push_accessibility($new, accessibility) {
        if (this.parent) return this.parent.push_accessibility($new, accessibility);
    }

    push_arithmetic(token, script, opts = {}) {
        const cls = token2classname[token];
        if (!cls) throw new Error(`push_arithmetic: unknown token ${JSON.stringify(token)}`);
        const caret = this.push_binary(L[cls], false, script, opts);
        // `script` already selects precedence (`Ctor.input_priorities`); store it on the
        // created operator so `*ᵥ` / `ᵥ*` render and bind with the subscript, without each
        // caller re-deriving the node from `caret.parent`.
        if (script && caret?.parent) caret.parent.subscript = script;
        return caret;
    }

    push_attr(_caret) {
        throw new Error('push_attr is unexpected for ' + this.constructor.name);
    }

    /**
     * @param {Function} Ctor
     * @param {boolean} [skipBraceShortcut] see `insert_assign` / `insert_colon`
     * @param {string} [script] operator suffix or prefix used to select precedence
     */
    push_binary(Ctor, skipBraceShortcut = false, script, opts = {}) {
        const parent = this.parent;
        if (!parent) return undefined;
        if (parent instanceof L.LeanStatements) return parent.push_binary(Ctor, skipBraceShortcut, script, opts);
        // `fun x : T ↦ e` — the arrow wraps the whole typed binder, exactly like the
        // parenthesized form `fun (x : T) ↦ e`, instead of becoming the colon's rhs
        // (`fun (x : (T ↦ e))`), which broke `Lean.headTokens`.
        if (Ctor === L.Lean_mapsto) {
            let node = this;
            while (node.parent && !(node.parent instanceof L.LeanFun)) {
                if (node.parent instanceof L.LeanStatements || node.parent instanceof L.LeanModule) {
                    node = null;
                    break;
                }
                node = node.parent;
            }
            if (node instanceof L.LeanColon && node.parent instanceof L.LeanFun) {
                const level = this.level;
                const caret = new L.LeanCaret(this.indent, level);
                node.parent.replace(node, new Ctor(node, caret, node.indent, level));
                return caret;
            }
        }
        // A slice colon inside a Get index must wrap the whole application
        // (`relu (i + 1 - l) : end`), not attach to the last argument.
        // Application stack priority there is 18 and colon priority is 19, so
        // the colon would otherwise become a child of the application and be
        // serialized as a type ascription. Bubble the colon out instead.
        // Leave `=>` (also priority 19) attached as before.
        if (
            Ctor === L.LeanColon &&
            parent instanceof L.LeanArgsSpaceSeparated &&
            Lean.isGetIndexApplication(parent)
        ) {
            return parent.push_binary(Ctor, skipBraceShortcut, script, opts);
        }
        if ((Ctor.input_priorities?.[script] ?? Ctor.input_priority) > parent.stack_priority) {
            const level = this.level;
            const caret = new L.LeanCaret(this.indent, level);
            parent.replace(this, new Ctor(this, caret, this.indent, level));
            return caret;
        }
        // A trailing caret in a binder list is only the cursor for a following
        // `:`. Leaving it there prints indent spaces on the colon's line, which
        // have no span, so the line check compares the caret to the first binder.
        if (
            Ctor === L.LeanColon &&
            this instanceof L.LeanCaret &&
            parent instanceof L.LeanArgsNewLineSeparated &&
            parent.args[parent.args.length - 1] === this
        ) {
            parent.args.pop();
            this.parent = null;
        }
        return parent.push_binary(Ctor, skipBraceShortcut, script, opts);
    }

    push_block_comment(comment, docstring, _commentLine = null) {
        throw new Error(`push_block_comment is unexpected for ${this.constructor.name}`);
    }

    /**
     * `![…]` / `!![…]` — open a bang-bracket list on `this`.
     * A caret is the list body; any other node is juxtaposed (`K ![ψ, φ]`).
     * Caller has already consumed the bangs so `start_idx` points at `[`.
     * @param {string} modifier optional second ! or subscript
     */
    openBangBracket(modifier, self) {
        const {indent, level} = this;
        const parent = this.parent;
        const caret = this instanceof L.LeanCaret ? this : new L.LeanCaret(indent, level);
        const bracket = new L.LeanBracket(caret, indent, level);
        let vec = new L.LeanNot(bracket, indent, level);
        if (modifier === '!') vec = new L.LeanNot(vec, indent, level);
        else if (modifier) vec.subscript = modifier;
        bracket.leadingSpace = L.LeanBracket.takeSpace(self);
        if (this instanceof L.LeanCaret) {
            parent.replace(this, vec);
        } else if (parent instanceof L.LeanArgsSpaceSeparated) {
            parent.push(vec);
        } else {
            parent.replace(this, new L.LeanArgsSpaceSeparated([this, vec], indent, level));
        }
        return caret;
    }

    push_left(func, prevToken) {
        switch (func) {
            case 'LeanParenthesis':
            case 'LeanBracket':
            case 'LeanBrace':
            case 'LeanStrictImplicit':
            case 'LeanAngleBracket':
            case 'LeanFloor':
            case 'LeanCeil':
            case 'LeanNorm':
            case 'LeanWhiteSquareBracket':
            case 'LeanDoubleAngleQuotation':
            case 'LeanInner':
            case 'LeanSingleAngleQuotation': {
                // `f^[n] (x)` is iterate-then-apply. The `(` belongs outside the
                // pow; folding it into the exponent prints `^ [n] (x)`, which
                // Lean reads as a power, not `Function.iterate`.
                if (
                    func === 'LeanParenthesis' &&
                    this instanceof L.LeanBracket &&
                    this.is_closed &&
                    this.parent instanceof L.LeanPow &&
                    this.parent.rhs === this &&
                    !(this.arg instanceof L.LeanArgsCommaSeparated)
                )
                    return this.parent.push_left(func, prevToken);
                const {indent, level} = this;
                const caret = new L.LeanCaret(indent, level);
                if (func === 'LeanBracket') {
                    if (prevToken === ' ') {
                        let self = this;
                        let par = self.parent;
                        while (par) {
                            if (par instanceof L.Lean_equiv || par instanceof L.LeanNotEquiv) {
                                const newNode = new (L[func])(caret, indent, level);
                                par.replace(self, new L.LeanArgsSpaceSeparated([self, newNode], indent, level));
                                return caret;
                            }
                            self = par;
                            par = par.parent;
                        }
                    } else if (
                        this instanceof L.LeanToken ||
                        this instanceof L.LeanProperty ||
                        this instanceof L.LeanGet ||
                        this instanceof L.LeanGetElemQue ||
                        this instanceof L.LeanGetElemQuote ||
                        this instanceof L.LeanNot && this.isBracketNotation ||
                        this instanceof L.LeanUnaryArithmeticPost ||
                        this instanceof L.LeanBracket ||
                        this instanceof L.LeanDoubleAngleQuotation ||
                        (this instanceof L.LeanPairedGroup && this.is_Expr())
                    ) {
                        this.parent.replace(this, new L.LeanGet(this, caret, indent, level));
                        return caret;
                    }
                }
                if (
                    func === 'LeanWhiteSquareBracket' &&
                    prevToken !== ' ' &&
                    (this instanceof L.LeanToken ||
                        this instanceof L.LeanProperty ||
                        this instanceof L.LeanGet ||
                        this instanceof L.LeanGetElemQue ||
                        this instanceof L.LeanGetElemQuote ||
                        this instanceof L.LeanGetWhiteSquareBracket ||
                        this instanceof L.LeanNot && this.isBracketNotation ||
                        this instanceof L.LeanUnaryArithmeticPost ||
                        this instanceof L.LeanBracket ||
                        this instanceof L.LeanWhiteSquareBracket ||
                        (this instanceof L.LeanPairedGroup && this.is_Expr()))
                ) {
                    this.parent.replace(this, new L.LeanGetWhiteSquareBracket(this, caret, indent, level));
                    return caret;
                }
                const paired = new (L[func])(caret, indent, level);
                // `C(α, β)` — no token between the name and `(`. Reprinting a space
                // makes Lean apply the identifier `C` to a tuple.
                if (func === 'LeanParenthesis' && prevToken !== ' ' && prevToken !== '\n' && prevToken !== '')
                    paired.tightLeft = true;
                if (this.parent instanceof L.LeanArgsSpaceSeparated) this.parent.push(paired);
                else this.parent.replace(this, new L.LeanArgsSpaceSeparated([this, paired], indent, level));
                return caret;
            }
            default:
                throw new Error(`push_left: unexpected ${func}`);
        }
    }

    push_line_comment(comment) {
        if (this.parent) return this.parent.push_line_comment(comment);
        throw new Error(`push_line_comment: no parent for ${this.constructor.name}`);
    }

    push_minus() {
        throw new Error('push_minus is unexpected for ' + this.constructor.name);
    }

    push_multiple(funcName, caret) {
        const parent = this.parent;
        if (!parent) throw new Error('push_multiple: no parent');
        const Ctor = L[funcName];
        if (parent instanceof Ctor) {
            parent.push(caret);
        } else {
            parent.replace(this, new Ctor([this, caret], this.indent, this.level));
        }
        return caret;
    }

    push_or() {
        const parent = this.parent;
        if (!parent) return undefined;
        const Ctor = L.Lean_lor;
        return Ctor.input_priority > parent.stack_priority
            ? this.push_multiple('Lean_lor', new L.LeanCaret(this.indent, this.level))
            : parent.push_or();
    }

    push_post_unary(funcName) {
        const parent = this.parent;
        if (!parent) return undefined;
        // `a.b⁻¹` / `Prod.snd⁻¹' s` — the postfix applies to the whole dotted name
        if (parent instanceof L.LeanProperty && parent.rhs === this && this instanceof L.LeanToken)
            return parent.push_post_unary(funcName);
        const Ctor = L[funcName];
        if (Ctor.input_priority > parent.stack_priority) {
            const created = new Ctor(this, this.indent, this.level);
            parent.replace(this, created);
            // The caret is the postfix node itself, so a following binary operator
            // (`x⁻¹ * b`, `x² + 1`) takes `x⁻¹` as its lhs instead of splitting `x`
            // out of the postfix (which printed `x * b⁻¹`).
            return created;
        }
        return parent.push_post_unary(funcName);
    }

    push_quote(_quote) {
        throw new Error('push_quote is unexpected for ' + this.constructor.name);
    }

    push_right(funcName) {
        if (this.parent) return this.parent.push_right(funcName);
    }

    push_token(word) {
        return this.append(new L.LeanToken(word, this.indent, this.level), 'token');
    }

    regexp() {
        return [];
    }

    relocate_last_comment() {}

    split(_syntax) {
        return [this];
    }

    strFormat() {
        const n = this.args.length;
        if (n === 0) return '';
        return Array(n).fill('%s').join(' ');
    }

    strArgs() {
        return this.args ?? [];
    }

    tokens_space_separated() {
        return [];
    }

    toLatex(syntax) {
        const fmt = this.latexFormat();
        const args = this.latexArgs(syntax);
        if (args.length) return String(fmt).format(...args);
        return fmt;
    }

    *traverse() {
        yield this;
    }
}

// After `class Lean` on purpose: the class binding is uninitialized until its declaration runs,
// and methods only read `L` at call time.
const L = Lean.classes;
