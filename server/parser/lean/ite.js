/**
 * If-then-else: `LeanIte` (`if` / `then` / `else`).
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { LeanArgs } from './abstract.js';
import { Lean } from './base.js';
import { leanSubtreeContains } from './utility.js';

const L = Lean.classes;

export class LeanIte extends LeanArgs {
    static { this.register(); }

    static input_priority = 60;

    constructor(args, indent, level, parent = null) {
        super(args, indent, level, parent);
        /** `true` until a newline or a non-one-line `else` is parsed. */
        this.inline = true;
    }

    get stack_priority() {
        // Keep the pattern assignment inside the condition of `if let … := … then`.
        if (!this.then && this.if?.firstToken()?.text === 'let') return L.LeanAssign.input_priority - 1;
        return 23;
    }

    get if() {
        return this.args[0];
    }
    set if(v) {
        this.args[0] = v;
        if (v) v.parent = this;
    }

    get then() {
        return this.args[1] ?? null;
    }
    set then(v) {
        if (this.args.length < 2) this.args.push(v);
        else this.args[1] = v;
        if (v) v.parent = this;
        if (v && !(v instanceof L.LeanCaret) && !LeanIte.is_oneliner(v)) this.not_inline();
    }

    get else() {
        return this.args[2] ?? null;
    }
    set else(v) {
        while (this.args.length < 3) this.args.push(undefined);
        this.args[2] = v;
        if (v != null && typeof v === 'object') v.parent = this;
        if (!LeanIte.is_oneliner(v)) this.not_inline();
    }

    /**
     * `if p then a else b` → `{Ite: [p, a, b]}`. The generic `LeanArgs`
     * serializer would emit a bare `[p, a, b]` array, losing the head — so an
     * `if` inside a `∑` scope looked like a conjunction. `if h : p` keeps the
     * proposition (the `LeanColon` wrapper holds the name in `lhs`).
     */
    toJSON(ctx = { leaves: new Map() }) {
        const part = (node) => (node == null ? null : node.toJSON(ctx));
        const cond = this.if instanceof L.LeanColon ? this.if.rhs : this.if;
        return { Ite: [part(cond), part(this.then), part(this.else)] };
    }

    echo() {
        const [$if, then, $else] = this.args;
        let token = null;
        if ($if instanceof L.LeanColon) {
            token = $if.args[0];
        }
        if (then) this.echo_then(token);
        if ($else) this.echo_else(token);
    }

    /** @param {Lean | null} token */
    echo_else(token) {
        const part = this.else;
        part.echo();
        if (token) {
            if (part instanceof LeanIte) LeanIte.echo_part(part.then, token);
            else LeanIte.echo_part(part, token);
        }
    }

    /** @param {Lean | null} token */
    echo_then(token) {
        const part = this.then;
        part.echo();
        if (token) LeanIte.echo_part(part, token);
    }

    insert_colon(caret) {
        if (caret === this.if) {
            const c = new L.LeanCaret(caret.indent, caret.level);
            this.replace(caret, new L.LeanColon(caret, c, caret.indent, caret.level));
            return c;
        }
        return caret.push_binary(L.LeanColon);
    }

    insert_else(caret) {
        if (!this.else) {
            const c = new L.LeanCaret(this.elseIndent ?? this.indent + 2, caret.level);
            this.else = c;
            this.newlineBehindElse = false;
            return c;
        }
        if (this.parent) return this.parent.insert_else(this);
    }

    insert_if(caret) {
        if (caret instanceof L.LeanCaret) {
            if (caret === this.else) {
                const indent = this.newlineBehindElse ? caret.indent : this.indent;
                this.else = new LeanIte([caret], indent, caret.level);
                return caret;
            }
            if (caret === this.then) {
                if (caret.indent < this.indent + 2) caret.indent = this.indent + 2;
                this.then = new LeanIte([caret], caret.indent, caret.level);
                return caret;
            }
        }
        // A nested `if` that extends a branch term already in place, e.g.
        // `then\n  return if p then x else y`. The branch holds a completed
        // term (not its caret), so start a nested `LeanIte` and join it to that
        // term as space-separated application — the same construction
        // `Lean.insert_ite` produces for `term if …` at statement level.
        if (this.then != null && (this.then === caret || leanSubtreeContains(this.then, caret)))
            return caret.parent.insert_ite(caret);
        if (this.else != null && (this.else === caret || leanSubtreeContains(this.else, caret)))
            return caret.parent.insert_ite(caret);
        throw new Error(`LeanIte.insert_if: unexpected for ${this.constructor.name}`);
    }

    insert_newline(caret, newline_count, indent, next) {
        if (caret === this.then) {
            if (caret instanceof L.LeanCaret && this.if instanceof L.LeanAssign && indent > this.indent) {
                caret.indent = indent;
                caret.stampFollowingLine(newline_count - 1);
                this.then = new L.LeanStatements([caret], indent, caret.level);
                this.not_inline();
                return caret;
            }
            if (indent <= this.indent && next !== 'else' && !(caret instanceof L.LeanCaret))
                return super.insert_newline(caret, newline_count, indent, next);
            if (caret instanceof L.LeanCaret || caret instanceof L.LeanTactic || caret instanceof L.LeanLet || next === 'else')
                this.not_inline();
            if (next === 'else') this.elseIndent = indent;
            if (caret instanceof L.LeanTactic || caret instanceof L.LeanLet) {
                const stmt = new L.LeanStatements([caret], caret.indent, caret.level);
                this.then = stmt;
                // The break before `else` is emitted by `strFormat`. A caret in
                // that slot has no span; prepending `echo` then shifts it off
                // the branch's first line.
                const holes = next === 'else' ? newline_count - 1 : newline_count;
                for (let i = 0; i < holes; i++) {
                    caret = new L.LeanCaret(caret.indent, caret.level);
                    stmt.push(caret);
                }
            }
            return caret;
        }
        if (caret === this.else) {
            if (caret instanceof L.LeanCaret || caret instanceof L.LeanTactic || caret instanceof L.LeanLet) {
                this.not_inline();
                this.newlineBehindElse = true;
            }
            if (caret instanceof L.LeanCaret) {
                // `else\n  exfalso` — the branch caret is born on the `else` line
                // and then becomes the nullary tactic's argument. The body is the
                // following line; the break itself is printed by `strFormat`.
                caret.indent = indent;
                caret.stampFollowingLine(newline_count - 1);
                return caret;
            }
            if (indent > this.indent && (caret instanceof L.LeanTactic || caret instanceof L.LeanLet)) {
                const stmt = new L.LeanStatements([caret], caret.indent, caret.level);
                this.else = stmt;
                for (let i = 0; i < newline_count; i++) {
                    caret = new L.LeanCaret(caret.indent, caret.level);
                    stmt.push(caret);
                }
                return caret;
            }
        }
        if (this.parent) return this.parent.insert_newline(this, newline_count, indent, next);
    }

    insert_tactic(caret, func) {
        if (caret instanceof L.LeanCaret && Lean.currentLine === this.line) {
            let scope = this.parent;
            while (scope && !(scope instanceof L.LeanBy || scope instanceof L.LeanDef)) scope = scope.parent;
            if (!(scope instanceof L.LeanBy)) return this.insert_word(caret, func);
        }
        if (caret instanceof L.LeanCaret) {
            this.replace(
                caret,
                new L.LeanTactic(func, caret, this.indent + 2, caret.level),
            );
            return caret;
        }
        const c = new L.LeanCaret(this.indent + 2, caret.level);
        this.replace(
            caret,
            new L.LeanStatements(
                [caret, new L.LeanTactic(func, c, this.indent + 2, caret.level)],
                this.indent + 2,
                caret.level,
            ),
        );
        return c;
    }

    insert_then(caret) {
        if (!this.then) {
            const c = new L.LeanCaret(this.indent + 2, caret.level);
            this.then = c;
            return c;
        }
        throw new Error(`LeanIte.insert_then: unexpected for ${this.constructor.name}`);
    }

    is_indented() {
        const p = this.parent;
        if (p instanceof LeanIte && p.inline) return false;
        return !p || p instanceof L.LeanStatements || p instanceof L.LeanArgsNewLineSeparated || (p instanceof LeanIte && (!p.then || this === p.then));
    }

    /**
     * Whether a direct branch child prints on its own indented line. An `if`
     * keeps its `then` on the condition line when the branch shares that line,
     * and an `else` branch that shares the `else` line is not indented again;
     * only branches that start on a later line carry their own indent.
     * @param {Lean} node
     */
    static branchIndented(node) {
        const p = node?.parent;
        if (!(p instanceof LeanIte) || p.inline || (node !== p.then && node !== p.else)) return false;
        if (typeof node.line === 'number') {
            if (node === p.then) {
                const ifEnd = p.if != null ? Lean.lastSourceLine(p.if) : -1;
                if (ifEnd >= 0) return node.line > ifEnd;
            } else {
                return p.newlineBehindElse === true;
            }
        }
        return true;
    }

    /** Branch is a one-liner (nested `LeanIte` only if that node is itself `inline`). */
    static is_oneliner(node) {
        if (node == null || typeof node !== 'object') return false;
        if (node instanceof L.LeanStatements || node instanceof L.LeanArgsNewLineSeparated) return false;
        if (node instanceof LeanIte) return node.inline;
        return true;
    }

    latexArgs(syntax) {
        const cases = [];
        let cur = this;
        while (true) {
            const [$if, then, els] = cur.strip_parenthesis();
            const ifL = $if.toLatex(syntax);
            const thenL = then.toLatex(syntax);
            cases.push(`{${thenL}} & {\\color{blue}\\text{if}}\\ ${ifL} `);
            if (!(els instanceof LeanIte)) {
                cases.push(els.toLatex(syntax));
                break;
            }
            cur = els;
        }
        return cases;
    }

    latexFormat() {
        let n = 0;
        let cur = this;
        while (true) {
            const [, , els] = cur.strip_parenthesis();
            n++;
            if (!(els instanceof LeanIte)) break;
            cur = els;
        }
        const rows = Array(n).fill('%s').join('\\\\');
        return `\\begin{cases} ${rows} \\\\ {%s} & {\\color{blue}\\text{else}} \\end{cases}`;
    }

    /** Mark this `ite` (and any enclosing `ite` that uses it as a branch) as not inline. */
    not_inline() {
        this.inline = false;
        const p = this.parent;
        if (p instanceof LeanIte && (p.then === this || p.else === this)) p.not_inline();
    }

    relocate_last_comment() {
        const els = this.else;
        if (els instanceof L.LeanStatements || els instanceof LeanIte) els.relocate_last_comment();
    }

    split(syntax) {
        const then = this.then;
        const $else = this.else;
        if (then && $else) {
            const self = this.clone();
            const sIf = self.args[0];
            const sThen = self.args[1];
            const sElse = self.args[2];
            self.args = [sIf];
            const statements = [self];
            if (sThen instanceof L.LeanStatements) sThen.swap_echo_star(syntax, statements);
            else statements.push(sThen);
            if (sElse instanceof LeanIte) {
                const sp = sElse.split(syntax);
                sp[0].args[2] = 0;
                statements.push(...sp);
            } else {
                statements.push(new LeanIte([], this.indent, $else.level));
                if (sElse instanceof L.LeanStatements) sElse.swap_echo_star(syntax, statements);
                else statements.push(...sElse.split(syntax));
            }
            return statements;
        }
        return [this];
    }

    strFormat() {
        const $if = this.args[0];
        const then = this.args[1];
        const $else = this.args[2];
        if (!then && !$else) {
            if ($if == null) return 'else';
            if ($else === 0) return 'else if %s then';
            return 'if %s then';
        }
        const thenStart = typeof then?.line === 'number' ? then.line : -1;
        const ifEnd = $if != null ? Lean.lastSourceLine($if) : -1;
        const thenOnIfLine = thenStart >= 0 && ifEnd >= 0 && thenStart <= ifEnd;
        if (!$else) return this.inline || thenOnIfLine ? 'if %s then %s' : 'if %s then\n%s';
        if (this.inline) return 'if %s then %s else %s';
        // `then\n  p / q else 0` — `else` stays on the branch line. A break here
        // prints `else` one line later than the stamps on `else` and its body.
        const elseLine = typeof $else?.line === 'number' ? $else.line : -1;
        const thenEnd = then != null ? Lean.lastSourceLine(then) : -1;
        if ($else != null && elseLine >= 0 && thenEnd >= 0 && elseLine <= thenEnd) {
            const thenFmt = then == null ? '' : '%s';
            const elseFmt = '%s';
            return `if %s then\n${thenFmt} else ${elseFmt}`;
        }
        const indent_else = ' '.repeat(this.elseIndent ?? this.indent);
        const inlineElse = this.newlineBehindElse === false
            && !($else instanceof L.LeanStatements || $else instanceof L.LeanArgsNewLineSeparated);
        // `else⏎  if …` is two lines. `else if …` stays one line when the nested
        // `if` was parsed on the `else` line (`newlineBehindElse` stays false).
        const elseIfNextLine = $else instanceof LeanIte && this.newlineBehindElse === true;
        const sep = elseIfNextLine
            ? '\n' + ' '.repeat($else.indent ?? this.indent + 2)
            : (inlineElse || $else instanceof LeanIte ? ' ' : '\n');
        const thenFmt = then == null ? '' : '%s';
        const elseFmt = $else == null ? '' : '%s';
        // A single-statement `then` block reprints with a trailing newline (its trailing
        // `LeanCaret`). Adding the format's own `\n` there would emit a blank line before
        // `else`, desyncing the reprint's line count from the nodes' line stamps (and the
        // echo line-count check). Only add the separator when the branch does not supply it.
        const thenTrailing = then != null && String(then).endsWith('\n');
        if (thenOnIfLine) {
            const breakBeforeElse = thenTrailing ? '' : '\n';
            return `if %s then ${thenFmt}${breakBeforeElse}${indent_else}else${sep}${elseFmt}`;
        }
        const beforeElse = thenTrailing ? '' : '\n';
        return `if %s then\n${thenFmt}${beforeElse}${indent_else}else${sep}${elseFmt}`;
    }

    static echo_part(part, token) {
        const echo = new L.LeanTactic('echo', token.clone(), part.indent, part.level);
        if (part instanceof L.LeanStatements) part.unshift(echo);
        else if (part.parent) {
            const at = part.line ?? 1;
            Lean.shiftLines(part.root, at, 1);
            echo.setEchoLine(at);
            part.parent.replace(part, new L.LeanStatements([echo, part], part.indent, part.level));
        }
    }
}
