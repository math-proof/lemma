/**
 * Declarations and binders: `LeanDef`, `theorem` / `abbrev` / `lemma`,
 * `let` / `have` / `set` / `replace` / `show`. JS also has `where`, `class`,
 * `instance`, `macro`, and `syntax` live in this cluster.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { LeanArgs, LeanBinary, LeanUnary } from './abstract.js';
import { LeanBy, LeanDeclarationEquations, LeanTacticSyntax } from './tactic.js';
import { leanIsInfixContinue, PostUnary } from './utility.js';
import { Lean, jsonHead } from './base.js';

const L = Lean.classes;

export class LeanDef extends LeanArgs {
    static { this.register(); }

    get stack_priority() {
        return 7;
    }

    get operator() {
        return 'def';
    }

    get pathToken() {
        return jsonHead(this.operator);
    }

    /**
     * @param {string|Lean} accessibility
     * @param {Lean|number} name
     * @param {number} [indent]
     * @param {number} [level]
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(accessibility, name, indent, level, parent = null) {
        if (level === null || level === undefined) {
            indent = name;
            name = accessibility;
            // No modifier: `accessibility` resolves from the file context (see the getter).
            accessibility = null;
            level = name instanceof L.Lean ? name.level : 0;
        }
        super([name], indent, level, parent);
        // Anchor the declaration at its keyword until an attribute is attached.
        if (Lean.currentLine != null) this.line = Lean.currentLine;
        this.args.unshift(null);
        this.kwargs.accessibility = accessibility;
    }

    /**
     * Explicit modifier when written (`private lemma`, `public theorem`), otherwise the
     * file default: declarations in a Lean 4.9 `module` file are module-private unless
     * marked `public`; plain files default to `public`.
     */
    get accessibility() {
        const accessibility = this.kwargs.accessibility;
        if (accessibility != null) return accessibility;
        const { root } = this;
        return root instanceof L.LeanModule && root.is_module_file ? 'private' : 'public';
    }

    set accessibility(v) {
        this.kwargs.accessibility = v;
    }

    get attribute() {
        return this.args[0];
    }

    set attribute(v) {
        this.args[0] = v;
        if (v) {
            v.parent = this;
            this.line = v.line;
        }
    }

    get assignment() {
        return this.args[1];
    }

    static openEquations(node, indent, newlineCount) {
        for (let p = node; p; p = p.parent) {
            if (p instanceof L.LeanAssign || p instanceof LeanDeclarationEquations) return null;
            const declaration = p instanceof LeanDef;
            const local = p instanceof L.LeanLet;
            if (!declaration && !local) continue;
            if (indent <= p.indent) return null;
            const header = declaration ? p.assignment : p.arg;
            if (declaration ? p.operator !== 'def' : p.operator !== 'let' || header.firstToken()?.text !== 'rec')
                return null;
            // A leading | can start the result type (e.g. |a| = 1) after comments.
            if (header instanceof L.LeanColon) {
                const rhs = header.rhs;
                const lines = rhs instanceof L.LeanStatements ? rhs.args : [rhs];
                if (lines.every(arg => arg instanceof L.LeanCaret || arg instanceof L.LeanLineComment || arg instanceof L.LeanBlockComment))
                    return null;
            }
            const equations = new LeanDeclarationEquations(header, indent, header.level);
            equations.line = header.line;
            if (declaration) p.assignment = equations;
            else p.arg = equations;
            let caret;
            for (let i = 1; i <= newlineCount; i++) {
                caret = new L.LeanCaret(indent, header.level).stampFollowingLine(i);
                equations.push(caret);
            }
            // Bare macro_rules has no printed header inside its equation block.
            if (p instanceof L.LeanMacroRules && header instanceof L.LeanCaret)
                equations.line = header.line = p.line + newlineCount;
            return caret;
        }
        return null;
    }

    set assignment(v) {
        this.args[1] = v;
        if (v) v.parent = this;
    }

    /**
     * The declaration starts at its keyword/name, not at a leading `@[…]` attribute
     * (the attribute is `args[0]`). This is the line lint reports for a declaration.
     */
    firstToken() {
        const attr = this.attribute;
        for (const arg of this.args) {
            if (!arg || arg === attr) continue;
            const token = arg.firstToken?.();
            if (token) return token;
        }
        return null;
    }

    get terminationSuffix() {
        return this.args[2] ?? null;
    }

    set terminationSuffix(v) {
        while (this.args.length < 3) this.args.push(null);
        this.args[2] = v;
        if (v) v.parent = this;
    }

    strArgs() {
        const [attr, assignment, suffix] = this.args;
        const args = attr == null ? [assignment] : [attr, assignment];
        if (suffix) args.push(suffix);
        return args;
    }

    /** Format string for the declaration keyword/signature/value, without the suffix. */
    declarationFormat(keyword = this.func, visibility = this.accessibility === 'public' ? null : this.accessibility) {
        const acc = visibility ? `${visibility} ` : '';
        let def = `${acc}${keyword} %s`;
        if (this.attribute) {
            const body = this.assignment;
            const attrLine = this.attribute.line;
            const bodyLine = body?.line;
            // `@[simp] theorem t` stays one line. `@[simp]\ntheorem t` keeps the break.
            const sameLine = typeof attrLine === 'number' && typeof bodyLine === 'number' && attrLine === bodyLine;
            def = sameLine ? `%s ${def}` : `%s\n${def}`;
        }
        return def;
    }

    strFormat() {
        return this.declarationFormat() + (this.terminationSuffix ? '%s' : '');
    }

    /** Termination hints are command metadata, not part of the rendered declaration. */
    latexArgs(syntax) {
        const args = this.strArgs();
        if (this.terminationSuffix) args.pop();
        return args.map((a) => (a instanceof Lean ? a.toLatex(syntax) : a));
    }

    latexFormat() {
        return this.declarationFormat();
    }

    toJSON() {
        const json = {
            [this.pathToken]: super.toJSON(),
            accessibility: this.accessibility,
        };
        if (this.attribute) json.attribute = this.attribute.toJSON();
        return json;
    }

    insert_tactic(caret, token) {
        return this.insert_word(caret, token);
    }

    is_indented() {
        return false;
    }

    relocate_last_comment() {
        const assignment = this.assignment;
        if (assignment instanceof L.LeanAssign || assignment instanceof L.LeanWhere)
            assignment.relocate_last_comment();
    }

    /**
     * Port of `LeanDef::insert_newline`.
     * Stops indented proof lines from bubbling to `LeanModule` (which would throw).
     */
    insert_newline(caret, newline_count, indent, next) {
        if (this.indent < indent) {
            if (caret === this.assignment) {
                const $new = this.push_args_indented(indent, newline_count);
                if ($new) return $new;
                // `theorem f {σ : T}\n    (h : P) : Q` — another binder group. The
                // generic hang only fires for a trailing token or parenthesis on
                // the declaration itself, not on its parameter list.
                if (caret instanceof L.LeanArgsSpaceSeparated) {
                    const hung = caret.push_args_indented(indent, newline_count, false);
                    if (hung) return hung;
                }
                if (caret instanceof L.LeanColon) {
                    if (caret.rhs instanceof L.LeanCaret) {
                        caret = caret.rhs;
                        caret.indent = indent;
                        this.assignment.rhs = new L.LeanStatements([caret], indent, caret.level);
                        return caret;
                    }
                } else if (caret instanceof L.LeanAssign) {
                    const {rhs} = this.assignment;
                    if (rhs instanceof L.LeanCaret) {
                        rhs.indent = indent;
                        this.assignment.rhs = new L.LeanStatements([rhs], indent, rhs.level);
                        return rhs;
                    }
                    if (rhs instanceof L.LeanArgsNewLineSeparated || rhs instanceof L.LeanStatements) {
                        const c = new L.LeanCaret(indent, rhs.level);
                        rhs.push(c);
                        return c;
                    }
                }
            }
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }
}

export class LeanLemma extends LeanDef {
    static { this.register(); }

    echo() {
        this.assignment.echo();
        const asn = this.assignment;
        if (asn instanceof L.LeanAssign && asn.rhs instanceof L.LeanBy) {
            const statement = asn.rhs.arg;
            if (statement instanceof L.LeanStatements) {
                const stmts = statement.args;
                for (let i = stmts.length - 1; i >= 0; i--) {
                    const stmt = stmts[i];
                    if (stmt.is_comment()) continue;
                    if (stmt instanceof L.LeanTactic || stmt instanceof LeanLet) {
                        const token = stmt.get_echo_token();
                        // try echo ⊢
                        if (token) {
                            const {indent, level} = statement;
                            const last = statement.args[statement.args.length - 1];
                            const at = (typeof last?.line === 'number' ? last.line : 0) + (last ? Math.max(1, String(last).split('\n').length) : 1);
                            const echo = new L.LeanTactic('echo', token, indent, level);
                            const attempt = new L.LeanTactic('try', echo, indent, level);
                            Lean.shiftLines(this.root, at, 1);
                            attempt.setEchoLine(at);
                            statement.push(attempt);
                        }
                        break;
                    }
                }
            }
        }
    }
}

/** A `theorem` is rendered (and echoed) exactly like a `lemma`. */
export class LeanTheorem extends LeanLemma {
    static { this.register(); }
}

/**
 * `Termination.suffix`: `termination_by …` followed by an optional `decreasing_by …`.
 * The two slots stay ordered and either may be absent (`decreasing_by` alone is legal).
 */
export class LeanTerminationSuffix extends LeanArgs {
    static { this.register(); }

    constructor(indent, level, parent = null) {
        super([null, null], indent, level, parent);
    }

    get terminationBy() {
        return this.args[0];
    }

    set terminationBy(v) {
        this.args[0] = v;
        if (v) v.parent = this;
    }

    get decreasingBy() {
        return this.args[1];
    }

    set decreasingBy(v) {
        this.args[1] = v;
        if (v) v.parent = this;
    }

    /** Print only the clauses that are present, each on its own declaration-level line. */
    strArgs() {
        return this.args.filter(Boolean);
    }

    strFormat() {
        return this.strArgs().map((clause) => {
            const blanks = clause === this.terminationBy
                ? (this.leadingBlanks || 0)
                : (this.decreasingLeadingBlanks || 0);
            return `${'\n'.repeat(blanks + 1)}%s`;
        }).join('');
    }

    is_indented() {
        return false;
    }

    toJSON() {
        return '';
    }

    latexFormat() {
        return '';
    }

    latexArgs() {
        return [];
    }
}

/** `termination_by [structural] [x y =>] measure`; `arg` is the measure term. */
export class LeanTerminationBy extends LeanUnary {
    static { this.register(); }

    constructor(arg, indent, level, parent = null) {
        super(arg, indent, level, parent);
        this.structural = false;
        this.vars = [];
        this.question = false;
    }

    get operator() {
        return 'termination_by';
    }

    get command() {
        return 'termination_by';
    }

    strFormat() {
        if (this.question) return 'termination_by?';
        const structural = this.structural ? ' structural' : '';
        const vars = this.vars.length ? ` ${this.vars.join(' ')} =>` : '';
        return `termination_by${structural}${vars} %s`;
    }

    insert_newline(caret, newline_count, indent, next) {
        if (caret === this.arg && indent <= this.indent && next === 'decreasing_by') {
            return this.parent.insert_newline(this, newline_count, indent, next);
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    /** The measure is a term: `left` / `right` here are variables, not tactics. */
    insert_tactic(caret, token) {
        return this.insert_word(caret, token);
    }

    is_indented() {
        return this.indent > 0;
    }

    toJSON() {
        return '';
    }
}

/** `decreasing_by tacticSeq` — same block behavior as `by`, but different surface keyword. */
export class LeanDecreasingBy extends LeanBy {
    static { this.register(); }

    get keyword() {
        return 'decreasing_by';
    }

    is_indented() {
        return this.indent > 0;
    }

    toJSON() {
        return '';
    }
}

export class LeanWhere extends LeanBinary {
    static { this.register(); }

    static input_priority = 18;

    get operator() {
        return 'where';
    }

    get command() {
        return 'where';
    }

    sep() {
        if (this.rhs instanceof L.LeanCaret) {
            // `where` heads an equation block (`inductive Foo where | …`): the
            // alternatives live in the parent `LeanDeclarationEquations`, whose
            // own `\n` join supplies the line break — emit no separator here so
            // we don't get a trailing space or a doubled newline before `|`.
            if (this.parent instanceof L.LeanDeclarationEquations) return '';
            return ' ';
        }
        return '\n';
    }

    /**
     * `def f : T where` is the structure instance `def f : T := { … }`.
     * The indented block is that instance's field list: one `LeanAssign` per field.
     */
    insert_newline(caret, newline_count, indent, next) {
        if (this.indent < indent && caret === this.rhs && this.rhs instanceof L.LeanCaret) {
            const rhs = this.rhs;
            rhs.indent = indent;
            const stmts = new L.LeanStatements([rhs], indent, rhs.level);
            stmts.structInst = true;
            this.rhs = stmts;
            return rhs;
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    /** Field proofs (`algebraMap_mem' a := by …`) live in the structure-instance body. */
    echo() {
        const rhs = this.rhs;
        if (rhs instanceof L.LeanStatements && rhs.structInst === true) {
            for (const field of rhs.args) field?.echo?.();
            return;
        }
        rhs?.echo?.();
    }

    relocate_last_comment() {
        this.rhs?.relocate_last_comment?.();
    }
}

export class LeanClass extends LeanDef {
    static { this.register(); }
}

export class LeanInstance extends LeanDef {
    static { this.register(); }
}

export class LeanSyntaxPost extends PostUnary(LeanUnary) {
    static { this.register(); }

    static input_priority = 100;
}

export class LeanSyntaxMany extends LeanSyntaxPost {
    static { this.register(); }

    get operator() { return '*'; }
}

export class LeanSyntaxMany1 extends LeanSyntaxMany {
    static { this.register(); }

    get operator() { return '+'; }
}

export class LeanSyntaxOptional extends LeanSyntaxPost {
    static { this.register(); }

    get operator() { return '?'; }
}

export class LeanDo extends LeanUnary {
    static { this.register(); }

    startInline() {
        this.inlineFirst = true;
        this.arg.indent = 0;
        this.arg = new L.LeanStatements([this.arg], this.indent + 1, this.level);
    }

    insert_newline(caret, count, indent, next) {
        if (caret instanceof L.LeanCaret && indent > this.indent) {
            caret.indent = indent;
            caret.stampFollowingLine(count - 1);
            caret.leadingBlanks = count - 1;
            this.arg = new L.LeanStatements([caret], indent, caret.level);
            return caret;
        }
        return super.insert_newline(caret, count, indent, next);
    }

    strFormat() { return this.inlineFirst ? 'do %s' : 'do\n%s'; }
}

export class LeanMacro extends LeanDef {
    static { this.register(); }

    get production() {
        const body = this.assignment;
        return body instanceof L.LeanRightarrow && body.lhs instanceof L.LeanColon ? body.lhs : null;
    }

    declarationFormat() {
        // Print the written visibility, even in a module with implicit private declarations.
        const keyword = this.priority == null ? 'macro' : `macro:${this.priority}`;
        return super.declarationFormat(keyword, this.kwargs.accessibility);
    }
}

export class LeanSyntax extends LeanDef {
    static { this.register(); }

    // Keyword precedence (syntax:80 or syntax:max). The optional
    // (priority := high) remains a separate named argument.
    priority = null;

    get isNamedParser() {
        return this.constructor === LeanSyntax && this.assignment instanceof L.LeanAssign;
    }

    static containsAtom(node) {
        for (let p = node; p; p = p.parent)
            if (p instanceof LeanDef) return p.constructor === LeanSyntax;
        return false;
    }

    get production() {
        const body = this.assignment;
        return body instanceof L.LeanColon ? body : null;
    }

    declarationFormat() {
        if (this.constructor !== LeanSyntax) return super.declarationFormat();
        const keyword = this.priority == null ? 'syntax' : `syntax:${this.priority}`;
        if (this.attribute || this.kwargs.accessibility) return super.declarationFormat(keyword);
        const first = this.assignment instanceof L.LeanArgsSpaceSeparated ? this.assignment.args[0] : this.assignment;
        if (first.line > this.line) return `${keyword}\n${' '.repeat(first.indent)}%s`;
        return `${keyword} %s`;
    }

    insert_newline(caret, count, indent, next) {
        if (this.constructor !== LeanSyntax) return super.insert_newline(caret, count, indent, next);
        // The result colon scopes over every preceding atom, including options.
        const body = this.assignment;
        if (indent > this.indent && !(body instanceof L.LeanColon)) {
            const atom = new L.LeanCaret(indent, caret.level).stampFollowingLine(count - 1);
            if (body instanceof L.LeanCaret) this.assignment = atom;
            else if (body instanceof L.LeanArgsSpaceSeparated) body.push(atom);
            else this.assignment = new L.LeanArgsSpaceSeparated([body, atom], body.indent, body.level);
            return atom;
        }
        return super.insert_newline(caret, count, indent, next);
    }
}

// binding tactic
export class LeanLet extends LeanTacticSyntax {
    static { this.register(); }

    static input_priority = 7;

    /**
     * @param {Lean} arg
     * @param {number} indent
     * @param {number} level
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(arg, indent, level, parent = null) {
        super([arg], indent, level, parent);
    }

    get command() {
        return 'let';
    }

    /**
     * Source keyword: `operator`, or its instance variant (`letI` / `haveI`) when the node was parsed from one.
     * `inst` is set by the parser (`base.js`, case 'haveI' / 'letI'); the tree shape is the same as `let` / `have`.
     */
    get keyword() {
        return this.inst ? `${this.operator}I` : this.operator;
    }

    /**
     * Find the first nested by tactic block under a term proof RHS
     * (e.g. funext fun om |-> by ...). Used by echo() and split().
     */
    static findNestedByStatements(node, seen = new Set()) {
        if (!node || typeof node !== 'object' || seen.has(node)) return null;
        seen.add(node);
        if (node instanceof L.LeanBy && node.arg instanceof L.LeanStatements) {
            return { by: node, stmts: node.arg };
        }
        // Never descend into a paired group: a structure literal `{ … }` holds field
        // values (`left_inv := by …`), not the `funext fun om ↦ by …` the caller wants.
        // Parentheses stay transparent (`(funext fun om ↦ by …)`).
        if (node instanceof L.LeanPairedGroup && !(node instanceof L.LeanParenthesis)) return null;
        if (Array.isArray(node.args)) {
            for (const a of node.args) {
                const found = LeanLet.findNestedByStatements(a, seen);
                if (found) return found;
            }
        }
        return null;
    }

    /**
     * Walk a term proof (e.g. funext fun om |-> by ... / fun _ |-> by ...) and echo nested by / calc bodies.
     * Top-level := by is handled directly in echo(); this covers the same split when by is nested in a term.
     */
    static echoNestedByBodies(node) {
        const nested = LeanLet.findNestedByStatements(node);
        if (nested) {
            nested.stmts.echo();
            return;
        }
        if (!node || typeof node !== 'object') return;
        if (node instanceof L.LeanCalc) {
            node.echo();
            return;
        }
        if (Array.isArray(node.args)) {
            for (const a of node.args) {
                if (a instanceof L.LeanCalc) a.echo();
            }
        }
    }

    echo() {
        const token = this.get_echo_token();
        const proof = this.args[0]?.rhs;
        if (proof instanceof L.LeanBy) {
            const stmt = proof.arg;
            if (stmt instanceof L.LeanStatements) stmt.echo();
        } else if (proof instanceof L.LeanCalc) {
            proof.echo();
        } else if (proof) {
            // have h : T := funext fun om |-> by ... -- RHS is a term, not by; still split the nested tactic block.
            LeanLet.echoNestedByBodies(proof);
        }
        if (token) {
            return [1, this, new L.LeanTactic('echo', token, this.indent, token.level)];
        }
    }

    get_echo_token() {
        const assign = this.args[0];
        if (assign instanceof L.LeanAssign) {
            const lhs = assign.lhs;
            if (lhs instanceof L.LeanAngleBracket) {
                const token = lhs.tokens_comma_separated().map((arg) => arg.clone());
                if (token.length === 1) return token[0];
                return new L.LeanArgsCommaSeparated(token, this.indent, lhs.level);
            }
            if (lhs instanceof L.LeanToken) return lhs.clone();
            if (lhs instanceof L.LeanColon && lhs.lhs instanceof L.LeanToken) return lhs.lhs.clone();
            if (lhs instanceof L.LeanArgsSpaceSeparated && lhs.args[0] instanceof L.LeanToken) return lhs.args[0].clone();
        }
    }

    insert_newline(caret, newline_count, indent, next) {
        if (caret === this.args[0]) {
            if (next === '<' && this.parent instanceof L.LeanSequentialTacticCombinator) {
                const c = new L.LeanCaret(indent, caret.level);
                this.push(c);
                return c;
            }
            // `have h⏎  (x : T) :` — a binder on the next, deeper-indented line
            // continues the named binders instead of closing the tactic and
            // becoming a sibling statement of the enclosing lemma.
            if (
                !(caret instanceof L.LeanCaret) &&
                !(caret instanceof L.LeanArgsSpaceSeparated) &&
                this.indent < indent &&
                !leanIsInfixContinue(next)
            ) {
                const c = new L.LeanCaret(indent, caret.level).stampFollowingLine(newline_count - 1);
                this.replace(caret, new L.LeanArgsSpaceSeparated([caret, c], caret.indent, caret.level));
                return c;
            }
        }
        return super.insert_newline(caret, newline_count, indent, next);
    }

    /**
     * Term-mode `let x := v; body` (e.g. a binder type `(h : let r := f; P r)`, or the rhs of `:=`):
     * a semicolon or aligned newline ends the value and starts the body in `args[1]`.
     * Without this, the `;` bubbles up to the enclosing `( … )` and splits the binder into
     * `LeanSemicolon`, losing the hypothesis.
     * In tactic position (`LeanStatements`, `by`, `·` blocks…) the `;` still separates tactics.
     */
    startTermBody(indent, newlineCount = 0) {
        const body = new L.LeanCaret(indent, this.args[0].level);
        if (newlineCount) {
            this.bodyBreak = '\n'.repeat(newlineCount) + ' '.repeat(indent);
            body.stampFollowingLine(newlineCount - 1);
        } else this.semicolon = true;
        this.push(body);
        return body;
    }

    get hasTermBody() {
        return this.semicolon || !!this.bodyBreak;
    }

    insert_semicolon(caret) {
        // A declaration conclusion after a newline uses a statement list.
        // Explicit ';' introduces a body here even though aligned newlines
        // normally keep the conclusion's lets as separate statements.
        const statements = this.parent;
        const colon = statements.parent;
        const conclusion = statements instanceof L.LeanStatements && colon instanceof L.LeanColon &&
            colon.rhs === statements && colon.parent instanceof LeanDef;
        if (caret === this.args[0] && this.args.length === 1 && (this.is_term() || conclusion))
            return this.startTermBody(this.indent);
        return super.insert_semicolon(caret);
    }

    /** `(h : let r := f; P r)` is a hypothesis iff its body `P r` is a proposition. */
    isProp(vars) {
        if (this.hasTermBody && this.args.length === 2) return this.args[1].isProp(vars);
        return super.isProp(vars);
    }

    /** Whether this `let` sits in term position, where `;` introduces the body rather than a new tactic. */
    is_term() {
        const parent = this.parent;
        if (parent instanceof L.LeanColon || parent instanceof L.LeanAssign) return parent.rhs === this;
        // `P ↔\n  let x := v\n  body` — the `let` is the iff operand, so the next
        // aligned line is the term body, not a sibling of the `↔`.
        if (parent instanceof L.Lean_leftrightarrow) return parent.rhs === this;
        if (parent instanceof L.LeanParenthesis) return true;
        if (parent instanceof LeanLet) return parent.hasTermBody && parent.args[1] === this;
        // `(h :⏎    let r := f; P r)`: the newline after `:` wraps the type in `LeanStatements`
        // (the lemma's own `:⏎ let …` conclusion is not affected: its colon is not inside `( … )` / `have`)
        if (parent instanceof L.LeanStatements) {
            const colon = parent.parent;
            return colon instanceof L.LeanColon && colon.rhs === parent &&
                (colon.parent instanceof L.LeanParenthesis || colon.parent instanceof LeanLet);
        }
        return false;
    }

    insert_sequential_tactic_combinator(caret, prevToken, nextToken) {
        const last = this.args[this.args.length - 1];
        if (caret === last) {
            if (caret instanceof L.LeanCaret) {
                this.replace(
                    caret,
                    new L.LeanSequentialTacticCombinator(
                        caret,
                        prevToken == '\n' ? caret.indent : this.indent,
                        caret.level,
                        prevToken == '\n',
                        nextToken == '\n'
                    ),
                );
            } else {
                const c = new L.LeanCaret(0, 0);
                this.push(new L.LeanSequentialTacticCombinator(c, this.indent, c.level, false, true));
            }
            return caret;
        }
        throw new Error(`insert_sequential_tactic_combinator is unexpected for ${this.constructor.name}`);
    }

    is_indented() {
        const parent = this.parent;
        // term-mode `(h : let r := f; P r)`: inline, no leading indentation
        if (parent instanceof L.LeanColon || parent instanceof L.LeanParenthesis || parent instanceof LeanLet)
            if (this.is_term()) return false;
        // `ideal U := let _ := e` — the let is the value, on the `:=` line.
        if (parent instanceof L.LeanAssign && this.is_term() && this.line != null && this.line === parent.line)
            return false;
        if (parent instanceof L.LeanSequentialTacticCombinator) return this.indent > 0;
        if (parent instanceof L.LeanTacticBlock) return this.indent > parent.indent;
        return !(parent instanceof L.LeanSemicolon);
    }

    toJSON(ctx = { leaves: new Map() }) {
        // A term `let x := v; body` is a local abbreviation. The fingerprint is
        // the body, so `let a' := b / a; …; x ∈ s` is `In(x, s)`, not `Let`.
        if (this.hasTermBody && this.args[1]) return this.args[1].toJSON(ctx);
        return {
            [this.pathToken]: this.args[0].toJSON(ctx),
        };
    }

    latexFormat() {
        const head = `{\\color{#00f}${this.command}${this.inst ? 'I' : ''}}\\ `;
        if (this.hasTermBody && this.args.length === 2) {
            if (this.semicolon) return head + '%s;\\ %s';
            // Align the complete binding and body, keeping the value beside :=.
            return '\\begin{aligned}&' + head + '%s\\\\&\\quad %s\\end{aligned}';
        }
        return head + Array(this.args.length).fill('%s').join('\\ ');
    }

    get operator() {
        return 'let';
    }

    split(syntax) {
        const assign = this.args[0];
        if (assign instanceof L.LeanAssign) {
            const proof = assign.rhs;
            if (
                (proof instanceof L.LeanBy && proof.arg instanceof L.LeanStatements) ||
                proof instanceof L.LeanCalc
            ) {
                const statements = assign.split(syntax);
                const Ctor = this.constructor;
                statements[0] = new Ctor(statements[0], this.indent, assign.level);
                if (this.inst) statements[0].inst = true;
                return statements;
            }
            // Term proof with nested by (funext fun om |-> by ...): flatten like := by
            if (proof) {
                const self = this.clone();
                const nested = LeanLet.findNestedByStatements(self.args[0].rhs);
                if (nested) {
                    const stmts = nested.stmts;
                    nested.by.arg = new L.LeanCaret(nested.by.indent, nested.by.level);
                    const statements = [self];
                    stmts.swap_echo_star(syntax, statements);
                    return statements;
                }
            }
        }
        return [this];
    }

    get stack_priority() {
        // term-mode `let x := v; body`: the body extends as far as possible, but a trailing `:=` / `where`
        // (`have h : let x := v; P x := proof`) belongs to the enclosing declaration
        return this.hasTermBody ? 18 : 7;
    }

    /** `let := v` / `have : T := v`: no name before `:=` / `:` */
    anonymous() {
        const assign = this.args[0];
        if (!(assign instanceof L.LeanAssign)) return false;
        const lhs = assign.lhs;
        return lhs instanceof L.LeanCaret || (lhs instanceof L.LeanColon && lhs.lhs instanceof L.LeanCaret);
    }

    strFormat() {
        const func = this.keyword;
        const parts = [];
        for (const arg of this.args) {
            if (arg instanceof L.LeanCaret);
            else if (this.hasTermBody && arg === this.args[1]) parts.push(this.bodyBreak ?? '; '); // term-mode `let x := v; body`
            else if (arg === this.args[0] && this.anonymous()) parts.push(''); // `let : T := v` / `letI := inst`
            else if (
                arg instanceof L.LeanSequentialTacticCombinator &&
                (arg.newlineBehind || arg.newlineBefore)
            ) {
                parts.push('\n');
            } else if (arg instanceof L.LeanWith && typeof arg.line === 'number') {
                // Break only when `with` starts after the value. A `with` that
                // shares the value's last line stays on that line.
                let prevEnd = -1;
                for (const earlier of this.args) {
                    if (earlier === arg) break;
                    if (earlier instanceof L.LeanCaret) continue;
                    prevEnd = Math.max(prevEnd, Lean.lastSourceLine(earlier));
                }
                if (arg.line > prevEnd) parts.push('\n' + ' '.repeat(arg.indent));
                else parts.push(' ');
            } else parts.push(' ');
            parts.push('%s');
        }
        return func + parts.join('');
    }
}

export class LeanHave extends LeanLet {
    static { this.register(); }

    get command() {
        return 'have';
    }

    get operator() {
        return 'have';
    }

    get_echo_token() {
        const assign = this.args[0];
        if (!(assign instanceof L.LeanAssign)) return;
        let token = assign.lhs;
        if (token instanceof L.LeanColon)
            token = token.lhs;
        if (token instanceof L.LeanCaret)
            token = new L.LeanToken('this', this.indent, token.level);
        if (token instanceof L.LeanArgsSpaceSeparated && token.args[0] instanceof L.LeanToken)
            token = token.args[0];
        if (
            token instanceof L.LeanAngleBracket &&
            token.arg instanceof L.LeanArgsCommaSeparated &&
            token.arg.args.every((arg) => arg instanceof L.LeanToken)
        ) {
            token = token.arg;
        }
        if (token instanceof L.LeanToken || token instanceof L.LeanArgsCommaSeparated) return token.clone();
    }

    sep() {
        const assign = this.args[0];
        if (assign instanceof L.LeanAssign) {
            const lhs = assign.lhs;
            if (lhs instanceof L.LeanCaret) return '';
            if (lhs instanceof L.LeanColon && lhs.lhs instanceof L.LeanCaret) return '';
        }
        return ' ';
    }

    strFormat() {
        const parts = [];
        for (let i = 0; i < this.args.length; i++) {
            const arg = this.args[i];
            if (i === 0) parts.push(this.sep());
            else if (arg instanceof L.LeanCaret);
            else if (this.semicolon && i === 1) parts.push('; '); // term-mode `have x := v; body`
            else if (
                arg instanceof L.LeanSequentialTacticCombinator &&
                (arg.newlineBehind || arg.newlineBefore)
            ) {
                parts.push('\n');
            } else parts.push(' ');
            parts.push('%s');
        }
        return this.keyword + parts.join('');
    }
}

export class LeanSet extends LeanLet {
    static { this.register(); }

    get command() {
        return 'set';
    }

    get operator() {
        return 'set';
    }
}

/** `replace h : T := proof` — same shape as `have`, but replaces the hypothesis `h`. */
export class LeanReplace extends LeanHave {
    static { this.register(); }

    get command() {
        return 'replace';
    }

    get operator() {
        return 'replace';
    }
}

export class LeanShow extends LeanTacticSyntax {
    static { this.register(); }

    /**
     * `show T\n    from p` — keep `from` on the show. The caret is replaced
     * when `from` is inserted (`hangingModifier`).
     * @param {Lean} node
     * @param {number} indent
     * @param {number} newline_count
     */
    static continueFrom(node, indent, newline_count) {
        for (let p = node.parent; p; p = p.parent) {
            if (p instanceof L.LeanDef || p instanceof L.LeanModule) return null;
            if (!(p instanceof LeanShow)) continue;
            if (p.indent >= indent) continue;
            if (p.args.some((a) => a instanceof L.LeanFrom)) return null;
            const caret = new L.LeanCaret(indent, node.level).stampFollowingLine(Math.max(0, newline_count - 1));
            caret.hangingModifier = true;
            p.push(caret);
            return caret;
        }
        return null;
    }

    constructor(arg, indent, level, parent = null) {
        super([arg], indent, level, parent);
    }

    get stack_priority() {
        return 7;
    }

    get operator() {
        return 'show';
    }

    is_indented() {
        const parent = this.parent;
        return parent instanceof L.LeanStatements || parent instanceof L.LeanArgsNewLineSeparated;
    }

    /**
     * Bare tactic `show T` restates the goal as T (defeq). Insert intermediate `echo ⊢`
     * so the next fragment shows that goal before later tactics. When `by` / `from` is
     * attached (`show T by …` / `show T from …`), echo into that proof body instead —
     * the by/from closes the shown goal, so no trailing turnstile after the whole show.
     */
    echo() {
        for (const a of this.args) {
            if (a instanceof L.LeanBy) {
                a.echo();
                return;
            }
            if (a instanceof L.LeanFrom) {
                a.echo();
                return;
            }
        }
        const token = new L.LeanToken('⊢', this.indent, this.level);
        return [1, this, new L.LeanTactic('echo', token, this.indent, this.level)];
    }

    toJSON() {
        return {
            [this.pathToken]: super.toJSON(),
        };
    }

    latexFormat() {
        const f = `{\\color{#00f}${this.func}}`;
        return `${f}\\ ${Array(this.args.length).fill('%s').join('\\ ')}`;
    }

    strFormat() {
        const parts = [this.func];
        // `show T from p` stays one line. `show\n  T` and `show T\n    from p` break.
        let prevEnd = typeof this.line === 'number' ? this.line : -1;
        for (const arg of this.args) {
            if (arg instanceof L.LeanCaret) {
                parts.push('%s');
                continue;
            }
            const argLine = typeof arg.line === 'number' ? arg.line : -1;
            if (argLine >= 0 && prevEnd >= 0 && argLine > prevEnd) {
                const own = typeof arg.stringIndent === 'function' ? arg.stringIndent() : 0;
                parts.push('\n' + (own > 0 ? '' : ' '.repeat(Math.max(0, arg.indent ?? 0))) + '%s');
            } else {
                parts.push(' %s');
            }
            if (argLine >= 0) prevEnd = Math.max(prevEnd, Lean.lastSourceLine(arg));
        }
        return parts.join('');
    }
}
