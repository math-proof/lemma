/**
 * AST-based lint rules on the lean.js parse tree (`server/parser/lean.js`).
 *
 * The tree stamps a 1-based `line` on every node (`server/parser/lean.js`) but has no columns, so these warnings
 * quote the offending statement (`String(node)`, the tree's own reprint) in `stmt` and report `node.line`.
 * A text search (`locate`) remains only as a fallback for synthetic quotes / `paren-redundant-arith`.
 * Parser failures abort linting before any rule runs.
 */
import '../../client/js/py.js';
import { compile, Lean, LeanModule } from '../../server/parser/lean.js';
import { json2regex } from '../../server/parser/lean/json2regex.js';

import { splitGivenProposition, givenPropositionRunMessage } from './scan.js';
import { defBodyExactWarning } from '../defPath.js';
import { productShape } from '../lemmaSection.js';
import { attributeRule, inlineAttribute } from './declarationAttribute.js';
import { asciiLeRule, asciiLeMessage, isAsciiComparison } from './asciiLe.js';

export const AST_RULES = new Set(['max-heartbeats', 'have-inline-once', 'have-underscore', 'given-prop-consecutive', 'given-implicit-dep', 'tactic-haveI', 'tactic-letI', 'let-fun-binder', 'tactic-rcases', 'tactic-by-cases', 'by-calc', 'calc-in-brackets', 'from-by', 'by-exact', 'term-mode-exact', 'joint-random-symbol', 'calc-after-assign', 'decl-keyword-dir', 'decl-grouping', 'public-section', 'public-lemma', 'redundant-public-theorem', 'unused-private-lemma', 'paren-getelem', 'fin-index-val', 'fin-getelem-app', 'getelem-explicit-app', 'matrix-shape-notation', 'paren-apparg', 'paren-redundant-type', 'paren-redundant-sum-sub', 'paren-redundant-pow', 'paren-redundant-binder', 'paren-redundant-arith', 'paren-redundant-ascription', 'prefer-unicode-type', 'prefer-unicode-pow', 'range-binder', 'literal-comparison', 'dot-notation', 'prefer-sqrt-notation', 'angle-by-multiline']);
AST_RULES.add('prefer-cube-root');
AST_RULES.add('prefer-imaginary-unit');
AST_RULES.add('prefer-pi');
AST_RULES.add('prefer-sin-cos');
AST_RULES.add('prefer-factorial-dot');
AST_RULES.add('prefer-sum-dot');
AST_RULES.add('prefer-max-dot');
AST_RULES.add('prefer-infix-heq');
AST_RULES.add('paren-redundant-proj');
AST_RULES.add('have-outside-and');
AST_RULES.add('named-args');
AST_RULES.add('fin-append-infix');
AST_RULES.add('proof-binop-newline');
AST_RULES.add('if-decide');
AST_RULES.add('unused-tactic-option');
AST_RULES.add('tactic-intro-underscores');
AST_RULES.add('set-option-header');
AST_RULES.add('fin-getelem-proof');
AST_RULES.add('nat-getelem-app');
AST_RULES.add('singleton-row-coercion');
AST_RULES.add('matrix-transpose');
AST_RULES.add('matrix-of-stack');
AST_RULES.add('matrix-binder-name');
AST_RULES.add('matrix-veccons-vstack');
AST_RULES.add('matrix-mulvec');
AST_RULES.add('dot-product');
AST_RULES.add(attributeRule);
AST_RULES.add(asciiLeRule);

/**
 * Term forms whose parentheses are load-bearing inside an ascription: `(fun y => F y : T)`
 * rebinds the colon into the lambda, `(a, b : α × β)` is no longer a tuple, and so on.
 * Even when the reprint happens to re-parse the same way, these stay parenthesized.
 */
const ASCRIPTION_KEEP_PARENS = new Set([
    'LeanFun', 'LeanIte', 'LeanBy', 'LeanBrace', 'LeanAngleBracket', 'LeanColon',
    'LeanArgsCommaSeparated', 'LeanMatch', 'LeanLet', 'LeanDo', 'Lean_calc',
    'LeanHave', 'Lean_suffices', 'LeanShow', 'LeanLambda',
]);

/** Parse one term in isolation (as a `have` value) and return the term node, or null. */
function parseTermNode(text) {
    try {
        const tree = compile(`private lemma __lint__ : True := by\n  have __h__ := ${text}\n  trivial\n`);
        for (const n of walk(tree)) {
            if (n?.constructor?.name === 'LeanHave') return n.args?.[0]?.rhs ?? null;
        }
    } catch {
        // unparseable wrapper: no suggestion
    }
    return null;
}

/** Per-file parse cache. The path is the key; the exact source is retained
 *  only to invalidate the entry when that path's contents change. */
const AST_CACHE = new Map();

/** Only successful module parses enter the cache. */
export function parseAst(source, filePath = null, label = filePath) {
    const text = String(source ?? '').replace(/\r/g, ''); // the parser warns on every CR
    if (filePath) {
        const cached = AST_CACHE.get(filePath);
        if (cached?.source === text) return cached.tree;
    }
    let tree;
    try {
        tree = compile(text);
        if (!(tree instanceof LeanModule)) throw new Error('expected a LeanModule');
    } catch (cause) {
        throw new Error(`[lean.js] ${label ?? '<input>'}: ${cause.message ?? cause}. Report this to @parser.`, { cause });
    }
    if (filePath) AST_CACHE.set(filePath, { source: text, tree });
    return tree;
}

const collapse = (s) => s.replace(/\s+/g, '');

/** the statement as printed by the tree, trimmed to its first lines / ~120 chars */
export function quote(node, maxLen = 120, maxLines = 2) {
    let s = String(node).replace(/^\n+/, '').replace(/\s+$/, '');
    const lines = s.split('\n');
    const ind = Math.min(...lines.filter((l) => l.trim()).map((l) => l.length - l.trimStart().length));
    s = lines.map((l) => l.slice(ind)).slice(0, maxLines).join('\n');
    const cut = lines.length > maxLines;
    if (s.length > maxLen) return `${s.slice(0, maxLen)}…`;
    return cut ? `${s} …` : s;
}

function* walk(node) {
    if (!node || typeof node !== 'object') return;
    yield node;
    if (Array.isArray(node.args)) for (const c of node.args) yield* walk(c);
}

function tokens(node, name) {
    const { LeanToken } = Lean.classes;
    let n = 0;
    for (const x of walk(node)) if (x instanceof LeanToken && x.text === name) n++;
    return n;
}

const isTrivia = (n) => {
    const { LeanCaret, LeanLineComment, LeanBlockComment } = Lean.classes;
    return n instanceof LeanCaret || n instanceof LeanLineComment || n instanceof LeanBlockComment;
};

// ---------------------------------------------------------------------------------------------------------------

/**
 * `have h … := …` whose name is used exactly once, by the very next statement, an `exact` / `apply`
 * (not `… at h`): inline it, e.g. `apply` with a hole and prove it afterwards.
 */
function haveInlineOnce(ctx, stmts) {
    const { LeanHave, LeanReplace, LeanAssign, LeanColon, LeanToken, LeanTactic, LeanAt, LeanLet, LeanSet, LeanFun } = Lean.classes;
    const args = stmts.args;
    for (let i = 0; i < args.length; i++) {
        const st = args[i];
        if (!(st instanceof LeanHave) || st instanceof LeanReplace || st.args.length !== 1) continue;
        const assign = st.args[0];
        if (!(assign instanceof LeanAssign)) continue;
        let lhs = assign.lhs;
        // typed `have h : T :=` whose type includes `fun`: the ascription may be
        // required for elaboration (`Measurable.of_eval` / `.comp` needs
        // `Measurable fun residual : (ℕ → ℝ) => ...`). Inlining would drop it
        // (Random / importance_sampling `hinner`).
        if (lhs instanceof LeanColon) {
            const typ = lhs.rhs;
            if (LeanFun && typ && [...walk(typ)].some((x) => x instanceof LeanFun)) continue;
            lhs = lhs.lhs;
        }
        if (!(lhs instanceof LeanToken) || !lhs.text || lhs.text === 'this' || lhs.text === '_') continue;
        const name = lhs.text;
        let j = i + 1;
        while (j < args.length && isTrivia(args[j])) j++;
        const next = args[j];
        if (!(next instanceof LeanTactic) || !['exact', 'apply'].includes(next.tacticName)) continue;
        if ([...walk(next)].some((x) => x instanceof LeanAt)) continue;
        if (tokens(next, name) !== 1) continue;
        // no other use in the rest of the block (until the name is bound again)
        let others = 0;
        for (let k = j + 1; k < args.length; k++) {
            const s = args[k];
            if ((s instanceof LeanLet || s instanceof LeanSet) && s.args[0] instanceof LeanAssign) {
                let l = s.args[0].lhs;
                if (l instanceof LeanColon) l = l.lhs;
                if (l instanceof LeanToken && l.text === name) break;
            }
            others += tokens(s, name);
        }
        if (others) continue;
        ctx.warnAst('have-inline-once', st,
            `\`${name}\` is used only once, by the next \`${next.tacticName}\`: inline it (e.g. \`apply\` with a hole \`_\` and prove it afterwards) instead of a \`have\``,
            2, next);
    }
}

// ---------------------------------------------------------------------------------------------------------------

/**
 * `have _ := ...` / `have _ : T := ...`: the underscore binder discards the result, so the `have` is redundant —
 * inline the RHS or drop the statement. Named `have h :=`, anonymous `have : T :=` (binds `this`), pattern
 * binders (`have ⟨_, h⟩ :=`), and `haveI` (see `tactic-haveI`) are out of scope. Not `let _ :=`.
 */
function haveUnderscore(ctx, node) {
    const { LeanHave, LeanReplace, LeanAssign, LeanColon, LeanToken } = Lean.classes;
    if (!(node instanceof LeanHave) || node instanceof LeanReplace || node.inst) return;
    if (node.args.length !== 1) return;
    const assign = node.args[0];
    if (!(assign instanceof LeanAssign)) return;
    let lhs = assign.lhs;
    if (lhs instanceof LeanColon) lhs = lhs.lhs;
    if (!(lhs instanceof LeanToken) || lhs.text !== '_') return;
    ctx.warnAst('have-underscore', node,
        '`have _ :=` is redundant: the underscore discards the result — inline or drop the `have`',
        1);
}

// ---------------------------------------------------------------------------------------------------------------

const PREDICATE_HEAD = /^(Is[A-Z]|Has[A-Z]|Odd$|Even$|Prime$|Nat\.Prime$|Squarefree$|Irreducible$|Continuous|Differentiable|Monotone|Antitone|StrictMono|StrictAnti|Injective$|Surjective$|Bijective$|Function\.|Measurable|AEMeasurable|Integrable|Summable|HasSum|Tendsto$|Filter\.Tendsto$|Nonempty$|Set\.Nonempty$|Finite$|Infinite$|Countable$|Bounded|BddAbove$|BddBelow$|Coprime$|Nat\.Coprime$|Disjoint$|Pairwise$|Antisymm|Symmetric$|Transitive$|Reflexive$|Convex|Concave|Fact$|Decidable$|Subsingleton$|Unique$)/;

const TYPE_HEAD = /^(Decidable|DecidablePred|DecidableEq|DecidableRel|Fintype|Finite|Inhabited|Nonempty|Set|Finset|List|Multiset|Matrix|Tensor|Fin|Option|Vector|Type\*?|Sort\*?)$/;

/** 'prop' | 'expr' | null for an explicit binder `(names : type)` */
function binderKind(names, type) {
    const { LeanBinaryBoolean, LeanQuantifier, LeanNot, Lean_lnot, LeanToken, LeanArgsSpaceSeparated, LeanRightarrow, Lean_rightarrow, LeanProperty } = Lean.classes;
    const hyp = names.length > 0 && names.every((n) => /^_?h/.test(n));
    const isProp = (t) => t instanceof LeanBinaryBoolean || t instanceof LeanQuantifier || t instanceof LeanNot || t instanceof Lean_lnot
        || ((t instanceof Lean_rightarrow || t instanceof LeanRightarrow) && isProp(t.rhs))
        || (t instanceof LeanToken && /^(True|False)$/.test(t.text));
    if (isProp(type)) return 'prop';
    // a type-valued binder (`Decidable p`, `(x : α) → Fintype …`) is never a proposition, whatever its name
    let last = type;
    while (last instanceof Lean_rightarrow || last instanceof LeanRightarrow) last = last.rhs;
    const lastHead = String(last instanceof LeanArgsSpaceSeparated ? last.args[0] : last).trim();
    if (TYPE_HEAD.test(lastHead)) return hyp ? null : 'expr';
    if (hyp) return 'prop';
    if (type instanceof LeanToken) return type.text === 'Prop' ? null : 'expr';
    if (type instanceof Lean_rightarrow || type instanceof LeanRightarrow) return 'expr';
    if (type instanceof LeanArgsSpaceSeparated || type instanceof LeanProperty) {
        const head = String(type instanceof LeanArgsSpaceSeparated ? type.args[0] : type).trim();
        return PREDICATE_HEAD.test(head) ? null : 'expr';
    }
    return null;
}

/** `name binders…` (the `LeanArgsIndented` before the declaration's `:`), or null */
function signature(decl) {
    const { LeanAssign, LeanColon, LeanArgsIndented } = Lean.classes;
    let sig = decl.args.find((a) => a instanceof LeanAssign)?.lhs;
    while (sig instanceof LeanAssign) sig = sig.lhs; // `lemma … : T := … := by` nests assigns
    if (sig instanceof LeanColon) sig = sig.lhs;
    return sig instanceof LeanArgsIndented ? sig : null;
}

/** declaration name (first token of the signature), or null */
function declName(decl) {
    const { LeanAssign, LeanColon, LeanToken, LeanProperty, LeanArgsIndented, LeanArgsSpaceSeparated } = Lean.classes;
    let sig = decl.args.find((a) => a instanceof LeanAssign)?.lhs;
    while (sig instanceof LeanAssign) sig = sig.lhs; // `lemma … : T := … := by` nests assigns
    if (sig instanceof LeanColon) sig = sig.lhs;
    while (sig instanceof LeanArgsIndented || sig instanceof LeanArgsSpaceSeparated) sig = sig.args?.[0];
    if (sig instanceof LeanProperty && sig.lhs instanceof LeanToken && sig.rhs instanceof LeanToken) {
        return `${sig.lhs.text}.${sig.rhs.text}`; // dotted name `Foo.bar`
    }
    return sig instanceof LeanToken ? sig.text : null;
}

/** inside a declaration's signature (binders / conclusion) rather than its proof */
function inSignature(node) {
    const { LeanAssign, LeanLemma, LeanTheorem, LeanDef } = Lean.classes;
    for (let p = node; p?.parent; p = p.parent) {
        const a = p.parent;
        if (a instanceof LeanAssign && a.lhs === p && (a.parent instanceof LeanLemma || a.parent instanceof LeanTheorem || a.parent instanceof LeanDef || a.parent instanceof LeanAssign)) {
            let d = a;
            while (d instanceof LeanAssign) d = d.parent;
            if (d instanceof LeanLemma || d instanceof LeanTheorem || d instanceof LeanDef) return true;
        }
    }
    return false;
}

/** explicit binders of the `-- given` section of a lemma: [{ node, names, type, kind }] */
function givenBinders(decl) {
    const { LeanAssign, LeanColon, LeanArgsIndented, LeanArgsNewLineSeparated, LeanArgsSpaceSeparated, LeanParenthesis, LeanLineComment, LeanToken } = Lean.classes;
    const sig = signature(decl);
    if (!sig) return null;
    const lines = sig.args.find((a) => a instanceof LeanArgsNewLineSeparated);
    if (!lines) return null;
    const k = lines.args.findIndex((a) => a instanceof LeanLineComment && a.text.trim() === 'given');
    if (k < 0) return null;
    const out = [];
    for (const item of lines.args.slice(k + 1)) {
        if (item instanceof LeanLineComment) break; // another section marker
        const groups = item instanceof LeanArgsSpaceSeparated ? item.args : [item];
        for (const g of groups) {
            if (!(g instanceof LeanParenthesis) || !(g.arg instanceof LeanColon)) { out.push({ node: g, names: [], type: null, kind: null }); continue; }
            const c = g.arg;
            const nameNodes = c.lhs instanceof LeanArgsSpaceSeparated ? c.lhs.args : [c.lhs];
            if (!nameNodes.every((n) => n instanceof LeanToken)) { out.push({ node: g, names: [], type: null, kind: null }); continue; }
            const names = nameNodes.map((n) => n.text);
            out.push({ node: g, names, type: c.rhs, kind: binderKind(names, c.rhs) });
        }
    }
    return out;
}

/** names bound by the binder part of a quantifier / big operator / `fun`, and its parts evaluated outside the scope */
function binderParts(b) {
    const { LeanToken, LeanColon, LeanArgsSpaceSeparated, LeanParenthesis, LeanBrace } = Lean.classes;
    const names = [];
    const outside = [];
    const visit = (x) => {
        if (x instanceof LeanToken) names.push(x.text);
        else if (x instanceof LeanArgsSpaceSeparated) x.args.forEach(visit);
        else if (x instanceof LeanParenthesis || x instanceof LeanBrace) visit(x.arg);
        else if (x instanceof LeanColon || (x && x.lhs != null && x.rhs != null)) { visit(x.lhs); outside.push(x.rhs); } // `i : Fin n`, `k ∈ s`, `x > 0`
        else if (x) outside.push(x);
    };
    visit(b);
    return { names, outside };
}

/** does `node` mention `name` free (not re-bound by `∀ name, …` / `∑ name ∈ s, …` / `fun name => …` / a match-lambda arm)? */
function mentions(node, name) {
    const { LeanToken, LeanBigOperator, LeanFun, LeanRightarrow, Lean_mapsto } = Lean.classes;
    if (!node || typeof node !== 'object') return false;
    if (node instanceof LeanToken) return node.text === name;
    // `fun | p => e | q => e`: each arm binds its own pattern, and a name bound by one arm is not bound in another.
    // Must run before any `node.arg instanceof …` check: on a match lambda `.arg` is a `LeanBar`.
    if (node instanceof LeanFun && node.is_match_lambda) {
        return node.args.some((bar) => {
            const arrow = bar?.arg;
            if (!arrow || arrow.lhs == null || arrow.rhs == null) return mentions(bar, name);
            const { names, outside } = binderParts(arrow.lhs);
            if (outside.some((o) => mentions(o, name))) return true;
            return names.includes(name) ? false : mentions(arrow.rhs, name);
        });
    }
    let scope = null;
    if (node instanceof LeanBigOperator && node.args?.length === 2) scope = [node.args[0], node.args[1]];
    else if (node instanceof LeanFun && (node.arg instanceof LeanRightarrow || node.arg instanceof Lean_mapsto)) scope = [node.arg.lhs, node.arg.rhs];
    if (scope) {
        const { names, outside } = binderParts(scope[0]);
        if (outside.some((o) => mentions(o, name))) return true;
        return names.includes(name) ? false : mentions(scope[1], name);
    }
    return Array.isArray(node.args) && node.args.some((c) => mentions(c, name));
}

/**
 * An explicit binder under `-- given` whose names occur free in a *later binder of any kind*
 * (proposition, expression, instance, …) is not a given: it should be `{names : type}` above
 * `-- given`. Propositions stay. A name rebound by `∀` / `∃` / `∑` / `∏` / `fun` inside the later
 * binder's type does not count (`mentions`). A later proposition uses the "referenced by" wording;
 * a non-propositional dependent binder uses "determined by `(i : Fin (d + d))`" (the whole binder).
 * Returns true when it warned.
 */
function givenImplicitDep(ctx, decl, bs = givenBinders(decl)) {
    if (!bs) return false;
    let warned = false;
    for (let a = 0; a < bs.length; a++) {
        const b = bs[a];
        if (b.kind === 'prop' || !b.names.length || !b.type) continue;
        if (b.kind == null && b.names.every((n) => /^_?h/.test(n))) continue;
        if (String(b.node).includes(':=')) continue;
        // any later binder whose type mentions `n` determines `n` (proposition or not); `mentions`
        // ignores names rebound by ∀/∃/∑/∏/fun inside that type.
        const hits = b.names.map((n) => {
            const hyps = bs.slice(a + 1).filter((p) => p.type && mentions(p.type, n));
            const prop = hyps.filter((p) => p.kind === 'prop');
            const dep = hyps.filter((p) => p.kind !== 'prop');
            return { n, hyps, prop, dep };
        });
        const referenced = hits.filter((h) => h.hyps.length);
        if (!referenced.length) continue;
        const shown = quote(b.node, 80, 1);
        const imp = shown.startsWith('(') && shown.endsWith(')') ? `{${shown.slice(1, -1)}}` : `{${b.names.join(' ')} : …}`;
        // a non-propositional dependent binder determines the name; show the whole binder, not just its name.
        const hasDep = referenced.some((h) => h.dep.length);
        const desc = (h) => {
            const parts = [];
            if (h.dep.length) parts.push(`determined by ${h.dep.map((p) => `\`${quote(p.node, 80, 1)}\``).join(', ')}`);
            const propNames = [...new Set(h.prop.flatMap((p) => p.names))];
            if (propNames.length) parts.push(`referenced by ${propNames.map((n) => `\`${n}\``).join(', ')}`);
            return parts.join(' and ');
        };
        if (referenced.length === b.names.length) {
            const subject = hasDep ? referenced.map((h) => `\`${h.n}\``).join(', ') : `\`${shown}\``;
            ctx.warnAst('given-implicit-dep', b.node,
                `${subject} is ${referenced.map(desc).join('; ')}; it is not a given — change it to \`${imp}\` above \`-- given\``);
        } else {
            for (const h of referenced) {
                const subject = hasDep ? `\`${h.n}\`` : `\`${h.n}\` in \`${shown}\``;
                ctx.warnAst('given-implicit-dep', b.node,
                    `${subject} is ${desc(h)}; it is not a given — change \`${h.n}\` to \`{${h.n} : …}\` above \`-- given\``);
            }
        }
        warned = true;
    }
    return warned;
}

function givenPropConsecutive(ctx, binders) {
    const binder = splitGivenProposition(binders ?? [], (item) => item.kind);
    if (binder) ctx.warnAst('given-prop-consecutive', binder.node, givenPropositionRunMessage);
}

// ---------------------------------------------------------------------------------------------------------------

/** `haveI` / `letI` (the parser flags them with `inst`): use `have` / `let` */
function instanceVariant(ctx, node) {
    const { LeanHave } = Lean.classes;
    if (!node.inst || inSignature(node)) return; // in a statement, `letI` / `haveI` may be needed for instances
    const [rule, kw, plain] = node instanceof LeanHave ? ['tactic-haveI', 'haveI', 'have'] : ['tactic-letI', 'letI', 'let'];
    ctx.warnAst(rule, node, `use \`${plain}\` instead of \`${kw}\``, 1);
}

/**
 * `let x : A → B := fun a => e` → `let x (a : A) : B := e`.
 * Pair each binder with a non-dependent arrow. Preserve any remaining result type.
 * Not an AGENTS.md rule.
 */
function letFunBinder(ctx, node) {
    const {
        LeanAssign, LeanColon, Lean_rightarrow, LeanFun, LeanRightarrow, Lean_mapsto, LeanToken, LeanArgsSpaceSeparated,
    } = Lean.classes;
    if (node.operator !== 'let' || node.inst) return;
    const assign = node.args?.[0];
    if (!(assign instanceof LeanAssign)) return;
    const colon = assign.lhs;
    if (!(colon instanceof LeanColon) || !(colon.lhs instanceof LeanToken)) return;
    let value = unwrapParens(assign.rhs);
    while (value instanceof Lean.classes.LeanArgsNewLineSeparated && value.args.length === 1)
        value = unwrapParens(value.args[0]);
    if (!(value instanceof LeanFun) || value.is_match_lambda) return;
    const lam = value.arg;
    if (!(lam instanceof LeanRightarrow) && !(lam instanceof Lean_mapsto)) return;
    const sp = (n) => String(n).replace(/\s+/g, ' ').trim();
    const show = (s) => (s.length > 100 ? `${s.slice(0, 97)}…` : s);
    const params = [];
    let result = colon.rhs;
    for (const arg of lam.lhs instanceof LeanArgsSpaceSeparated ? lam.lhs.args : [lam.lhs]) {
        const binder = singleFunBinder(arg);
        const arrow = unwrapParens(result);
        if (!binder || !(arrow instanceof Lean_rightarrow) || arrow.subscript || arrow.modifier) return;
        if (unwrapParens(arrow.lhs) instanceof LeanColon) return;
        if (binder.typeNode && collapse(String(binder.typeNode)) !== collapse(String(arrow.lhs))) return;
        // Moving a binder into the signature must not capture an outer name.
        if (mentions(arrow.rhs, binder.name)) return;
        params.push(`(${binder.name} : ${sp(binder.typeNode ?? arrow.lhs)})`);
        result = arrow.rhs;
    }
    const before = `let ${colon.lhs.text} : ${sp(colon.rhs)} := fun ${sp(lam.lhs)} ${lam.operator} ${sp(lam.rhs)}`;
    const after = `let ${colon.lhs.text} ${params.join(' ')} : ${sp(result)} := ${sp(lam.rhs)}`;
    ctx.warnAst('let-fun-binder', node,
        `\`${show(before)}\` → \`${show(after)}\`: write the function ${params.length === 1 ? 'parameter' : 'parameters'} on \`let\``,
        1);
}

/** One `fun` binder: a name, or `(name : type)` / `name : type`. Patterns and `i j` are rejected. */
function singleFunBinder(lhs) {
    const { LeanToken, LeanParenthesis, LeanColon, LeanArgsSpaceSeparated } = Lean.classes;
    let n = lhs;
    if (n instanceof LeanParenthesis) n = n.arg;
    if (n instanceof LeanToken) return { name: n.text, typeNode: null };
    if (!(n instanceof LeanColon)) return null;
    const names = n.lhs instanceof LeanArgsSpaceSeparated ? n.lhs.args : [n.lhs];
    if (names.length !== 1 || !(names[0] instanceof LeanToken)) return null;
    return { name: names[0].text, typeNode: n.rhs };
}

/**
 * `have h : T :=⏎ calc …`: the tree keeps the line break as a `LeanArgsNewLineSeparated` wrapping the `calc`
 * (the same-line form `:= calc` has the `LeanCalc` itself as the right-hand side).
 */
function calcAfterAssign(ctx, node) {
    const { LeanAssign, LeanArgsNewLineSeparated, LeanCalc } = Lean.classes;
    const assign = node.args[0];
    if (!(assign instanceof LeanAssign)) return;
    const rhs = assign.rhs;
    if (!(rhs instanceof LeanArgsNewLineSeparated) || rhs.args.length !== 1 || !(rhs.args[0] instanceof LeanCalc)) return;
    ctx.warnAst('calc-after-assign', node, `put \`calc\` on the same line right after \`:=\` (\`${node.keyword} … := calc\`), not on the next line`, 1);
}


/**
 * `y[i.val]` / `y[↑i]` / slice bounds: prefer bare Fin index `y[i]` (not `.val` or `↑`).
 * Only the index atom (or each comma-separated / colon bound) is checked; deeper `.val` / `↑`
 * inside arithmetic (`y[i.val + 1]`, `y[↑i + 1]`) is out of scope. Not an AGENTS.md rule
 * (user request via Random).
 */
function unwrapParens(node) {
    const { LeanParenthesis } = Lean.classes;
    let n = node;
    while (n instanceof LeanParenthesis) n = n.arg;
    return n;
}

function isValProjection(node) {
    const { LeanProperty, LeanToken } = Lean.classes;
    const n = unwrapParens(node);
    return n instanceof LeanProperty && n.rhs instanceof LeanToken && n.rhs.text === 'val' ? n : null;
}

/** `↑i` / `↑(…)` as a GetElem index atom (`Lean_uparrow`). */
function isUpArrowIndex(node) {
    const { Lean_uparrow } = Lean.classes;
    const n = unwrapParens(node);
    return n instanceof Lean_uparrow ? n : null;
}

/** Top-level index atoms of a GetElem index: comma parts, slice bounds; skip `; μ` measure tail. */
function* getElemIndexAtoms(idx) {
    const { LeanArgsCommaSeparated, LeanSemicolon, LeanColon, LeanCaret } = Lean.classes;
    if (!idx) return;
    if (idx instanceof LeanSemicolon) {
        yield* getElemIndexAtoms(idx.args[0]);
        return;
    }
    if (idx instanceof LeanArgsCommaSeparated) {
        for (const a of idx.args) yield* getElemIndexAtoms(a);
        return;
    }
    if (idx instanceof LeanColon) {
        if (idx.lhs && !(idx.lhs instanceof LeanCaret)) yield idx.lhs;
        if (idx.rhs && !(idx.rhs instanceof LeanCaret)) yield idx.rhs;
        return;
    }
    yield idx;
}

function finIndexVal(ctx, node) {
    const { LeanGet } = Lean.classes;
    if (!(node instanceof LeanGet)) return;
    const hits = [];
    for (const atom of getElemIndexAtoms(node.args[1])) {
        const prop = isValProjection(atom);
        if (prop) {
            const bad = String(prop).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
            const base = String(prop.lhs).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
            hits.push({ bad, base, kind: 'val' });
            continue;
        }
        const upNode = isUpArrowIndex(atom);
        if (upNode) {
            const bad = String(upNode).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
            const base = String(upNode.arg).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
            hits.push({ bad, base, kind: 'uparrow' });
        }
    }
    if (!hits.length) return;
    const show = (s) => (s.length > 40 ? `${s.slice(0, 37)}…` : s);
    const bits = hits.map(({ bad, base }) => `\`${show(base)}\` over \`${show(bad)}\``);
    ctx.warnAst('fin-index-val', node,
        `prefer ${bits.join('; ')} as a Fin GetElem/slice index (avoid \`.val\` and \`↑\`)`,
        1);
}


/**
 * Explicit `getElem base index proof` applications should use bracket notation
 * `base[index]'proof`. Only the fully explicit three-argument form is matched;
 * `getElem` with instance/container arguments or a different arity is skipped.
 */
function getelemExplicitApp(ctx, node) {
    const { LeanArgsSpaceSeparated, LeanToken } = Lean.classes;
    if (!(node instanceof LeanArgsSpaceSeparated) || node.args.length !== 4) return;
    const [head, baseNode, indexNode, proofNode] = node.args;
    if (!(head instanceof LeanToken) || head.text !== 'getElem') return;

    const raw = (n) => String(n ?? '').replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
    const rawBase = raw(baseNode);
    const rawProof = raw(proofNode);
    if (!rawBase || !rawProof) return;
    // A compound base must stay grouped: `(f x)[i]'h`, not `f x[i]'h`.
    const base = baseNode instanceof LeanToken || /^\(.*\)$/.test(rawBase)
        ? rawBase
        : `(${rawBase})`;
    // `a (m + i) h` prints with redundant parens around the index; brackets
    // already delimit it, so strip one transparent parenthesis layer.
    const index = raw(unwrapParens(indexNode));
    let proof = rawProof;
    // `v[i]'h` for a bare proof name; compound proof terms need a group:
    // `v[i]'(by omega)` / `v[i]'(Lemma.proof h)`.
    if (!(proofNode instanceof LeanToken) && !/^\(.*\)$/.test(proof)) proof = `(${proof})`;
    const suggestion = `${base}[${index}]'${proof}`;
    ctx.warnAst('getelem-explicit-app', node,
        `prefer bracket notation, \`${suggestion}\` over explicit \`${raw(node)}\``,
        1);
}

// Both Nat instances below apply the receiver to exactly ⟨index, proof⟩.
// Other GetElem instances can implement different lookups even for the same bound.
function finGetElemProof(ctx, sink, node, scope) {
    const { LeanGet, LeanToken, LeanColon, LeanAngleBracket, LeanArgsCommaSeparated,
        LeanArgsSpaceSeparated, Lean_rightarrow } = Lean.classes;
    if (node.parent instanceof LeanGet && node.parent.lhs === node) return;
    const indices = [];
    let base = node;
    while (base instanceof LeanGet) {
        const cast = unwrapParens(base.rhs);
        if (!(cast instanceof LeanColon) || !(cast.lhs instanceof LeanAngleBracket)) return;
        const pair = cast.lhs.arg;
        if (!(pair instanceof LeanArgsCommaSeparated) || pair.args.length !== 2) return;
        const fin = unwrapParens(cast.rhs);
        if (!(fin instanceof LeanArgsSpaceSeparated) || fin.args.length !== 2 || fin.args[0].text !== 'Fin') return;
        // Without the constructor's expected Nat type, a Fin variable would
        // select the original Fin instance instead of the Nat instance.
        const value = unwrapParens(pair.args[0]);
        if (value instanceof LeanToken && scope.get(value.text) &&
            !['ℕ', 'Nat'].includes(String(unwrapParens(scope.get(value.text))))) return;
        indices.push({ bound: String(fin), pair: pair.args });
        base = base.lhs;
    }
    if (!(base instanceof LeanToken)) return;
    let type = unwrapParens(scope.get(base.text));
    const matrix = 'Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt';
    const fn = 'Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt';
    const needed = new Set();
    let suggestion = base.text;
    let column = false;
    for (const { bound, pair: [index, proof] } of indices.reverse()) {
        if (type instanceof Lean_rightarrow) {
            if (String(unwrapParens(type.lhs)) !== bound) return;
            needed.add(fn);
            type = unwrapParens(type.rhs);
        } else {
            if (finMatrixIndexType(type, column ? 1 : 0) !== bound) return;
            needed.add(column ? fn : matrix);
            if (column) type = null;
            column = true;
        }
        if (suggestion !== base.text) suggestion = '(' + suggestion + ')';
        suggestion += `[${index}]'(${unwrapParens(proof)})`;
    }
    for (const { module } of ctx.scan?.imports ?? []) {
        needed.delete(module);
        // The general Matrix instance publicly imports the function lookup theorem.
        if (module === 'Instance.GetElem.Matrix.Type.Function.Fun_True' ||
            module === 'Theorem.GetElem.EqGet.Lt.Nat.FunctionFin') needed.delete(fn);
    }
    const hints = [...needed].map(m => `\`import ${m}\``).join(' and ');
    sink.warnAst('fin-getelem-proof', node, `Use \`${suggestion}\`` +
        (hints ? `; if the Nat lookup is unavailable, add ${hints}` : ''), 1);
}

// Keep the original AST for a local function signature. Only plain explicit
// binders can be treated as arrows without substituting dependent types.
function localFunctionParams(type) {
    const { LeanColon, LeanArgsSpaceSeparated, LeanToken, LeanParenthesis } = Lean.classes;
    if (!(type instanceof LeanColon) || !(type.lhs instanceof LeanArgsSpaceSeparated)) return null;
    const [name, ...params] = type.lhs.args;
    if (!(name instanceof LeanToken) || !params.length) return null;
    const binders = [];
    for (const param of params) {
        if (!(param instanceof LeanParenthesis) || !(param.arg instanceof LeanColon)) return null;
        const group = typedBinders(param);
        if (!group.length) return null;
        binders.push(...group);
    }
    return binders;
}

function natGetElemApp(sink, node, scope) {
    const raw = term => String(term).trim();
    const { LeanToken, Lean_rightarrow, LeanColon, LeanRightarrow, LeanTactic } = Lean.classes;
    const [head, index] = node.args;
    const name = scopedIdentifier(head);
    if (!index || !name || unwrapParens(index) instanceof Lean.classes.LeanAssign) return;
    const parent = node.parent;
    if ((parent instanceof LeanColon || parent instanceof LeanRightarrow) && parent.lhs === node) return;
    if (parent instanceof LeanTactic && INTRO_TACTICS.has(parent.tacticName)) return;
    const type = unwrapParens(scope.get(name));
    const params = localFunctionParams(type);
    if (params) {
        const [first, ...rest] = params;
        if (rest.some(b => mentions(b.type, first.name)) || mentions(type.rhs, first.name)) return;
    } else if (!(type instanceof Lean_rightarrow) || type.subscript || type.modifier) return;
    // A dependent domain (n : ℕ) is a colon, not a bare Nat token.
    const domain = unwrapParens(params ? params[0].type : type.lhs);
    if (!(domain instanceof LeanToken) || !['ℕ', 'Nat'].includes(domain.text) || scope.has(domain.text)) return;
    if (['Prop', 'Type', 'Sort'].includes(typeHeadName(type.rhs))) return;
    const replacement = [`${raw(head)}[${raw(unwrapParens(index))}]`, ...node.args.slice(2).map(raw)].join(' ');
    sink.warnAst('nat-getelem-app', node,
        `prefer \`${replacement}\` over \`${raw(node)}\` for the Nat-indexed function`, 1);
}

const INTRO_TACTICS = new Set(['intro', 'intros', 'rintro', 'rintros', 'obtain', 'rcases', 'introFacts']);

/**
 * Row or column index type of a `Fin`-indexed matrix binder type, or null. Accepts the `α ^ (m × n)`
 * sugar (→ `Fin m`) and the explicit `Matrix (Fin m) (Fin n) α`. The shipped
 * `GetElem (Matrix m n α) m (n → α)` instance indexes rows by `m`, so only a `Fin`-headed row
 * index maps onto the Fin getElem style; `Matrix m n α` with a non-`Fin` `m` is left alone.
 */
function finMatrixIndexType(type, axis = 0) {
    const { LeanPow, LeanArgsSpaceSeparated, LeanToken } = Lean.classes;
    const t = unwrapParens(type);
    // `α ^ (m × n)` → `Matrix (Fin m) (Fin n) α`, row index `Fin m`
    if (t instanceof LeanPow) {
        const dims = productShape(t);
        return dims?.length === 2 ? `Fin ${dims[axis]}` : null;
    }
    // `Matrix (Fin m) (Fin n) α`, row index `Fin m`
    if (t instanceof LeanArgsSpaceSeparated && t.args.length >= 3) {
        const head = t.args[0];
        if (!(head instanceof LeanToken) || head.text !== 'Matrix') return null;
        const row = unwrapParens(t.args[1 + axis]);
        if (row instanceof LeanArgsSpaceSeparated) {
            const fin = row.args[0];
            if (fin instanceof LeanToken && fin.text === 'Fin') return String(row).trim();
        }
    }
    return null;
}

/**
 * `fin-getelem-app`: a Fin-indexed function (`f : Fin d → α`; predicates `p : Fin d → Prop`
 * included) supports `f[t]` getElem indexing. The `GetElem (Fin n → α) ℕ α` instance
 * (`Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt`) coerces the Fin index to ℕ and
 * `get_elem_tactic` discharges `t < d`. The bracket form is preferred over `f t` for
 * readability (it also renders as a subscript in LaTeX).
 *
 * An anonymous-constructor index is exempt for functions: `f ⟨i, h⟩` (the function-view
 * translation of `v.get ⟨i, h⟩`) stays applied, because the bracket form needs an ascription
 * (`f[(⟨i, h⟩ : Fin n)]`) and reads worse than the applied Fin literal.
 *
 * The same style applies to a `Fin`-indexed matrix binder (`A : Matrix (Fin m) (Fin n) α`,
 * written `α ^ (m × n)`), whose shipped `GetElem (Matrix m n α) m (n → α)` instance reads a row
 * with `A[i]`. That instance lives in `Instance.LinearAlgebra.Matrix.GetElem`; without the
 * import, `A[i]` is ambiguous / `synthInstanceFailed` (`Matrix` is definitionally `m → n → α`),
 * so the message asks for it when absent. Two rewrite traps are called out: a redundant
 * `(A[i])` would trip `paren-getelem`, and an anonymous-constructor index must be ascribed
 * (`A[(⟨…⟩ : Fin m)]`) or it is ambiguous with the ℕ-indexed function `GetElem`.
 *
 * A `c`-headed application (`c : Fin n → Fin n`, the column map) gets one more note: the module
 * `Mathlib.GroupTheory.Perm.Cycle.Concrete` — carried by the file itself or by any transitive
 * import, possibly as `import Mathlib` — defines a global `c[…]` notation
 * (`notation3 "c[" (l,*) "]" => Cycle.formPerm (Cycle.ofList l) …`), so `c[t]` would parse as a
 * cycle literal instead of getElem. The note is plain prose: it says what to look for and how to
 * prune that unnecessary import (`node scripts/prune_import.js <module> --prune-mathlib`), without
 * lint resolving the import graph. Other heads (`a[…]`) are not claimed by that notation and keep
 * the plain message.
 */
function finGetElemApp(ctx, sink, decl) {
    const hasMatrixImport = !!ctx.scan?.imports?.some((i) => i.module === 'Instance.LinearAlgebra.Matrix.GetElem');
    // TEMPORARY notice: `Mathlib.GroupTheory.Perm.Cycle.Concrete` declares the global `c[…]`
    // notation today (`c[1, 2, 3]` = `Cycle.formPerm (Cycle.ofList [1, 2, 3]) …`), and any file
    // that reaches that module — directly, or through `import Mathlib` somewhere in its transitive
    // imports — parses `c[t]` as a cycle literal instead of getElem. Mathlib may make those
    // definitions private or move the notation at any time, so this note is a stopgap: delete it
    // (and this constant) once the `c[…]` notation is no longer exported by Mathlib.
    // Which module carries the import is left to the programmer (and `prune_import.js`), so the
    // note is prose, not an import-graph search.
    const cycleNote = '; `Mathlib.GroupTheory.Perm.Cycle.Concrete` (carried by this file or by any transitively imported module, directly or as `import Mathlib`) claims the `c[…]` notation, so `c[t]` parses as a cycle literal — remove that unnecessary import with `node scripts/prune_import.js <the importing module>.lean --prune-mathlib`';

    const {
        LeanBrace, LeanParenthesis, LeanBracket, LeanColon, Lean_rightarrow,
        LeanArgsSpaceSeparated, LeanToken, LeanRightarrow, LeanLambda, LeanAngleBracket,
        Lean_forall, Lean_exists, LeanFun, LeanAssign, LeanTactic,
    } = Lean.classes;
    // Only *binder* parens count: the declaration signature (incl. `-- given`) and `∀` / `∃` /
    // `fun` / `λ` binders. A `(e : T)` term ascription inside a proof or type — e.g. the common
    // `(m : Matrix …)` coercion `GL → Matrix` — is not a binder; treating it as one produced
    // `intro m hm`-style false positives.
    const binderParens = new Set();
    const markBinders = (root) => {
        for (const x of walk(root)) {
            if (x instanceof LeanParenthesis || x instanceof LeanBrace || x instanceof LeanBracket) binderParens.add(x);
        }
    };
    // Binder region: everything before the signature colon (the `LeanArgsIndented` / same-line
    // args list, incl. `-- given`). Do not require `LeanArgsIndented` — a one-line signature has
    // the binders directly under `LeanAssign`.
    let region = decl.args.find((a) => a instanceof LeanAssign)?.lhs;
    while (region instanceof LeanAssign) region = region.lhs;
    if (region instanceof LeanColon) region = region.lhs;
    if (region) markBinders(region);
    const colons = [];
    const applications = [];
    for (const n of walk(decl)) {
        if (n instanceof LeanColon) colons.push(n);
        if (n instanceof LeanArgsSpaceSeparated && n.args.length === 2 && n.args[0] instanceof LeanToken)
            applications.push(n);
        if ((n instanceof Lean_forall || n instanceof Lean_exists) && n.bound) markBinders(n.bound);
        else if (n instanceof LeanFun) {
            if (n.arg instanceof LeanRightarrow) markBinders(n.arg.lhs);
        } else if (LeanLambda && n instanceof LeanLambda) {
            const b = n.args?.[0] ?? n.arg;
            if (b) markBinders(b);
        }
    }
    // binder name → indexing family: `fun` for `f : Fin d → α`, `matrix` for a `Fin`-indexed
    // `Matrix` binder (with its row index type text).
    const binders = new Map();
    const addNames = (lhs, info) => {
        const names = lhs instanceof LeanArgsSpaceSeparated ? lhs.args : [lhs];
        for (const nm of names) if (nm instanceof LeanToken) binders.set(nm.text, info);
    };
    for (const n of colons) {
        const parent = n.parent;
        if (!binderParens.has(parent)) continue;
        const type = n.rhs;
        if (type instanceof Lean_rightarrow) {
            const domain = type.lhs;
            if (!(domain instanceof LeanArgsSpaceSeparated)) continue;
            const head = domain.args[0];
            if (head instanceof LeanToken && head.text === 'Fin') addNames(n.lhs, { kind: 'fun' });
            continue;
        }
        const row = finMatrixIndexType(type);
        if (row) addNames(n.lhs, { kind: 'matrix', row });
    }
    if (!binders.size) return;
    const matrixNotes = [];
    if (!hasMatrixImport) {
        matrixNotes.push('add `import Instance.LinearAlgebra.Matrix.GetElem` (without it the bracket fails with `synthInstanceFailed`: `Matrix` is definitionally `m → n → α`, so no `GetElem` is found)');
    }
    matrixNotes.push("drop redundant parens around the resulting GetElem (`Matrix.rotary' θ[i]`, not `Matrix.rotary' (θ[i])`)");
    matrixNotes.push('run `node scripts/lemmaMove.js` afterwards (the rewrite changes the derived lemma path)');
    const matrixSuffix = `; ${matrixNotes.join('; ')}`;
    for (const n of applications) {
        const head = n.args[0];
        if (!binders.has(head.text)) continue;
        // `{p q : Fin d → Prop}`: a binder's name list is not an application
        if (n.parent instanceof LeanColon && n.parent.lhs === n) continue;
        // `fun f t => …` / `λ f t => …`: a lambda's binder list is not an application
        if (n.parent instanceof LeanRightarrow && n.parent.args[0] === n) continue;
        if (LeanLambda && n.parent instanceof LeanLambda && n.parent.args[0] === n) continue;
        // `intro Mx hMx` / `rintro …`: a tactic's name list is not an application
        if (n.parent instanceof LeanTactic && INTRO_TACTICS.has(n.parent.tacticName)) continue;
        // `det M fun …`: the parser groups a trailing `fun` with the preceding argument, so `M` is
        // a tail argument of the outer application, not the applied function
        if (n.parent instanceof LeanArgsSpaceSeparated && n.parent.args[0] !== n) continue;
        const info = binders.get(head.text);
        // `f ⟨i, h⟩`: the function-view translation of `v.get ⟨i, h⟩` keeps the application form —
        // the bracket needs an ascription (`f[(⟨i, h⟩ : Fin n)]`) and reads worse than the applied
        // Fin literal, so an anonymous-constructor index is exempt for functions. A Fin-matrix
        // still warns, and the message asks for the ascription.
        const anon = unwrapParens(n.args[1]) instanceof LeanAngleBracket;
        if (info.kind !== 'matrix' && anon) continue;
        // Only the `c` head collides with the `Mathlib.GroupTheory.Perm.Cycle.Concrete` notation.
        const cycleNoteForHead = head.text === 'c' ? cycleNote : '';
        if (info.kind === 'matrix') {
            // `A ⟨…⟩` must become `A[(⟨…⟩ : Fin m)]`, not `A[⟨…⟩]`: the bare constructor is
            // ambiguous with the ℕ-indexed function `GetElem` reached by unfolding `Matrix`.
            const ascription = anon ? `; ascribe the anonymous-constructor index (\`${head.text}[(⟨…⟩ : ${info.row})]\`)` : '';
            sink.warnAst('fin-getelem-app', n,
                `prefer \`${head.text}[…]\` getElem indexing over \`${head.text} …\` for the Fin-matrix \`${head.text}\`${ascription}${matrixSuffix}${cycleNoteForHead}`,
                1);
            continue;
        }
        sink.warnAst('fin-getelem-app', n,
            `prefer \`${head.text}[…]\` getElem indexing over \`${head.text} …\` for the Fin-indexed function \`${head.text}\`${cycleNoteForHead}`,
            1);
    }
}



/** Product notation for a Fin-indexed matrix or a three-axis Torch tensor. */
function explicitShapeNotation(type) {
    const { LeanArgsSpaceSeparated, LeanToken } = Lean.classes;
    const t = unwrapParens(type);
    // exactly the explicit Mathlib application `Matrix (Fin m) (Fin n) α`
    if (!(t instanceof LeanArgsSpaceSeparated)) return null;
    const head = t.args[0];
    if (!(head instanceof LeanToken)) return null;
    if (head.text === 'Torch.Tensor' && t.args.length === 3) {
        const shape = unwrapParens(t.args[2]);
        if (!(shape instanceof Lean.classes.LeanBracket) ||
            !(shape.arg instanceof Lean.classes.LeanArgsCommaSeparated) || shape.arg.args.length !== 3) return null;
        return `${t.args[1]} ^ (${shape.arg.args.join(' × ')})`;
    }
    if (head.text !== 'Matrix' || t.args.length !== 4) return null;
    const finIndex = (node) => {
        const a = unwrapParens(node);
        if (!(a instanceof LeanArgsSpaceSeparated) || a.args.length !== 2) return null;
        const fin = a.args[0];
        if (!(fin instanceof LeanToken) || fin.text !== 'Fin') return null;
        return String(a.args[1]).trim();
    };
    const row = finIndex(t.args[1]);
    const col = finIndex(t.args[2]);
    if (!row || !col) return null;
    return `${t.args[3]} ^ (${row} × ${col})`;
}

/**
 * `matrix-shape-notation`: the explicit Mathlib type `Matrix (Fin m) (Fin n) α` should be the
 * shape notation `α ^ (m × n)` from `Syntax/Term/Pow_Prod.lean`, which expands to
 * exactly that application. A `-- given` binder is reported on the binder; the same type in an
 * ascription or a proof term (`(𝟙[m, n] : Matrix (Fin m) (Fin n) α)`) is reported on the
 * application. Both indices must be `Fin` and the node must be the 4-argument `Matrix`
 * application, so unrelated `Matrix` types stay silent; the sugar itself is a `LeanPow` and
 * never matches. When the file does not import the macro module yet, the warning also asks for
 * that import. Warn-only, no fix.
 */
function matrixShapeNotation(ctx, sink, decl) {
    const hasPowImport = ctx.scan?.imports?.some(i => i.module === 'Syntax.Term.Pow_Prod');
    const importHint = hasPowImport
        ? ''
        : '; add `import Syntax.Term.Pow_Prod` to use product shape notation';
    const covered = new Set();
    const bs = givenBinders(decl);
    if (bs) {
        for (const b of bs) {
            if (!b.type || !b.names.length) continue;
            const shape = explicitShapeNotation(b.type);
            if (!shape) continue;
            covered.add(unwrapParens(b.type));
            const names = b.names.join(' ');
            const written = `(${names} : ${String(b.type).trim()})`;
            const sug = `(${names} : ${shape})`;
            sink.warnAst('matrix-shape-notation', b.node,
                `${written} spells out the shape: write \`${sug}\` instead${importHint}`,
                1);
        }
    }
    for (const n of walk(decl)) {
        if (covered.has(n)) continue;
        const shape = explicitShapeNotation(n);
        if (!shape) continue;
        const written = String(n).trim();
        const sug = shape;
        sink.warnAst('matrix-shape-notation', n,
            `\`${written}\` should be simplified to \`${sug}\`${importHint}`,
            1);
    }
}

/**
 * `matrix-binder-name`: the two Fin-entry binders in matrix notation are the
 * row and column indices, so they use the canonical names `i` and `j`.
 * Covers both `[i < m] [j < n] body` and `[i < m, j < n] body`. A binder that
 * is already `_` stays anonymous; a requested rename is skipped when the
 * canonical name is already bound/used in its scope, avoiding a shadowing fix.
 * Warn-only, no automatic rename.
 */
function matrixBinderName(ctx, sink, decl) {
    if (/\.echo\.lean$/.test(String(ctx.file ?? ''))) return;
    const { LeanStack, Lean_lt, LeanToken } = Lean.classes;

    const binder = (rel) => {
        if (!(rel instanceof Lean_lt) || !(rel.lhs instanceof LeanToken)) return null;
        return { name: rel.lhs.text, nameNode: rel.lhs, dim: String(rel.rhs).trim() };
    };
    const hasTokenExcept = (root, name, excluded) => {
        for (const n of walk(root)) {
            if (n !== excluded && n instanceof LeanToken && n.text === name) return true;
        }
        return false;
    };

    for (const node of walk(decl)) {
        if (!(node instanceof LeanStack)) continue;
        let first = null;
        let second = null;
        let secondScope = node;
        let comma = false;

        const commaBinders = node.matrixFinBinders?.();
        if (commaBinders) {
            first = binder(commaBinders[0]);
            second = binder(commaBinders[1]);
            comma = true;
        } else {
            first = binder(node.bound);
            const inner = node.scope;
            if (first && inner instanceof LeanStack) {
                second = binder(inner.bound);
                secondScope = inner;
            }
        }
        if (!first || !second) continue;

        const checks = [
            { role: 'row', index: 0, current: first, canonical: 'i', scope: node },
            { role: 'column', index: 1, current: second, canonical: 'j', scope: secondScope },
        ];
        for (const check of checks) {
            const { role, index, current, canonical, scope } = check;
            if (current.name === canonical || current.name === '_') continue;
            const other = index === 0 ? second : first;
            if (other.name === canonical) continue;
            if (hasTokenExcept(scope, canonical, current.nameNode)) continue;

            const row = index === 0
                ? `[${canonical} < ${first.dim}]`
                : `[${first.name} < ${first.dim}]`;
            const col = index === 1
                ? `[${canonical} < ${second.dim}]`
                : `[${second.name} < ${second.dim}]`;
            const separator = comma ? ', ' : ' ';
            sink.warnAst('matrix-binder-name', node,
                `matrix ${role} index binder \`${current.name}\` should be named \`${canonical}\`; ` +
                `rename \`${current.name}\` and its uses in this matrix entry: ` +
                `\`${row}${separator}${col} …\``,
                1);
        }
    }
}

/**
 * Operators whose body is written `op[…](body)`. Those parentheses are the
 * notation's own delimiter and cannot be dropped (`𝔼[x[k]: π](x[k])`).
 */
const RANDOM_NOTATION_OPS = new Set(['𝔼', 'ℙ', '𝕍𝕒𝕣', 'ℂ𝕠𝕧']);

/**
 * Parentheses that close a ℙ / 𝔼 / 𝕍𝕒𝕣 / ℂ𝕠𝕧 notation body.
 * After promote, the paren is `LeanRandomBigOp.scope`. Before promote (ℂ𝕠𝕧 is
 * not promoted today), it is the argument immediately after a GetElem whose
 * head token is one of those operators. Same parent walk as
 * `LeanParenthesis.isProbExpectEventParen`, plus 𝕍𝕒𝕣 / ℂ𝕠𝕧.
 */
function isRandomNotationBodyParen(node) {
    const {
        LeanRandomBigOp,
        LeanGet,
        LeanToken,
        LeanArgsSpaceSeparated,
        LeanProperty,
    } = Lean.classes;
    let self = node;
    let p = node.parent;
    // trailing projection on an unpromoted body: `op[…](x[k]).toReal`
    if (LeanProperty && p instanceof LeanProperty && p.args[0] === node) {
        self = p;
        p = p.parent;
    }
    if (LeanRandomBigOp && p instanceof LeanRandomBigOp && p.scope === self) return true;
    if (!(p instanceof LeanArgsSpaceSeparated)) return false;
    const i = p.args.indexOf(self);
    if (i <= 0) return false;
    const head = p.args[i - 1];
    if (!(head instanceof LeanGet)) return false;
    const base = head.lhs ?? head.args?.[0];
    if (!(base instanceof LeanToken)) return false;
    return RANDOM_NOTATION_OPS.has(base.text);
}

/**
 * `(x[t])` / `(x[t:])` / `(name[t])`: a single parenthesis pair whose only content is a
 * GetElem / slice. GetElem binds tightly enough that the parens never change the parse
 * (`f (x[t])` == `f x[t]`; contrast `(f x)[t]`, whose arg is an application, not GetElem).
 * Also covers `(x)[t]` / `(x)[t]'h`, where the parentheses surround only an atomic base.
 * Compound bases such as `(f x)[t]` stay parenthesized because removing the pair changes
 * the application parse. Skips the body delimiters of ℙ / 𝔼 / 𝕍𝕒𝕣 / ℂ𝕠𝕧
 * (`𝔼[x[k]: π](x[k])` does not parse without them). Not an AGENTS.md rule (user request).
 */
function parenGetElem(ctx, node) {
    const { LeanParenthesis, LeanGet, LeanGetElemQuote, LeanGetElemQue, LeanColon, LeanAssign } = Lean.classes;
    if (!(node instanceof LeanParenthesis)) return;
    const parent = node.parent;
    // Only the entire index is delimited by brackets. Keep tuples, sections
    // and ascriptions (a bare colon can turn an index into a slice).
    if ((parent instanceof LeanGet || parent instanceof LeanGetElemQuote || parent instanceof LeanGetElemQue) &&
        parent.args[1] === node) {
        if (!node.arg || node.latexParenRequired() || node.arg instanceof LeanColon || node.arg instanceof LeanAssign) return;
        const suffix = parent instanceof LeanGetElemQuote ? `'${parent.args[2]}` :
            parent instanceof LeanGetElemQue ? '?' : '';
        const suggestion = `${parent.args[0]}[${node.arg}]${suffix}`;
        ctx.warnAst('paren-getelem', node,
            `\`${parent}\` → \`${suggestion}\`: parentheses around the entire index are redundant`,
            1, null, String(parent));
        return;
    }
    // `(c)[i]'h₁`: the pair is the base of an enclosing indexing node, not a wrapper
    // around the whole GetElem. Only names / dotted names are safe to unwrap.
    if (parent && parent.args?.[0] === node && parent !== node.arg &&
        (parent instanceof LeanGet || parent instanceof LeanGetElemQuote) && isBareName(node.arg)) {
        const expression = String(parent).trim();
        const unwrapped = expression.replace(/^\(/, '').replace(/\)(?=\[)/, '');
        ctx.warnAst('paren-getelem', parent,
            `\`${expression}\` → \`${unwrapped}\`: parentheses around the indexed base are redundant`,
            1, null, expression);
        return;
    }
    const arg = node.arg;
    if (!(arg instanceof LeanGet)) return;
    // tuples / cdot sections keep their parentheses even if nested oddly
    if (typeof node.latexParenRequired === 'function' && node.latexParenRequired()) return;
    // macro body delimiters: `latexParenRequired` covers 𝔼 / ℙ only, not 𝕍𝕒𝕣 / ℂ𝕠𝕧
    if (isRandomNotationBodyParen(node)) return;
    const inner = String(arg).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
    const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
    ctx.warnAst('paren-getelem', node,
        `\`(${show(inner)})\` → \`${show(inner)}\`: parentheses around a GetElem / slice are redundant`,
        1);
}
function isBareName(node) {
    const { LeanToken, LeanProperty } = Lean.classes;
    if (node instanceof LeanToken) return true;
    // dotted const only (`Nat.zero`, `AsPathRV.path`); not `Set.range fun …`
    if (node instanceof LeanProperty) return isBareName(node.lhs) && isBareName(node.rhs);
    return false;
}

/**
 * `f (x)` / `AsPathRV.path (s)`: a juxtaposition argument that is only a parenthesized bare
 * identifier / dotted const. Application binds tightly enough that the parens never change the
 * parse (`f (x)` == `f x`; contrast `f (x + 1)` / `g (f x)` / `BddAbove (Set.range fun …)`,
 * which need them). Skips `open Namespace (name)` lists. Not an AGENTS.md rule (user request).
 * Emitter note: `*.echo.lean` still prints these from Lean codegen (out of JS scope); this lint
 * catches handwritten sources.
 */
function parenAppArg(ctx, node) {
    const { LeanParenthesis, LeanArgsSpaceSeparated, LeanOpen } = Lean.classes;
    if (!(node instanceof LeanParenthesis)) return;
    const parent = node.parent;
    // only a trailing arg of a space-separated application (not the head, not binders/tuples)
    if (!(parent instanceof LeanArgsSpaceSeparated) || parent.args[0] === node) return;
    // `open Finset (range)`: the only-import list parens are required
    for (let p = parent, child = node; p; child = p, p = p.parent) {
        if (LeanOpen && p instanceof LeanOpen && p.localCommand !== child) return;
    }
    if (typeof node.latexParenRequired === 'function' && node.latexParenRequired()) return;
    const arg = node.arg;
    if (!isBareName(arg)) return;
    const inner = String(arg).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
    const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
    ctx.warnAst('paren-apparg', node,
        `\`(${show(inner)})\` → \`${show(inner)}\`: parentheses around a bare identifier / const app argument are redundant`,
        1);
}

/**
 * `(A[i].exp).sum` → `A[i].exp.sum`. A projection or index is already postfix, so
 * parentheses around it do not change the next field. `(f x).sum` and `(a + b).sum`
 * stay parenthesized: dropping those pairs changes the parse.
 */
function parenRedundantProj(ctx, node) {
    const { LeanParenthesis, LeanProperty, LeanGet } = Lean.classes;
    if (!(node instanceof LeanParenthesis)) return;
    const parent = node.parent;
    const receiver = parent?.lhs ?? parent?.args?.[0];
    if (!(parent instanceof LeanProperty) || receiver !== node) return;
    const inner = node.arg ?? node.args?.[0];
    const field = parent.rhs ?? parent.args?.[1];
    if (!(field instanceof Lean.classes.LeanToken) || !field.text) return;
    const transposeSum = inner instanceof Lean.classes.LeanTranspose && field.text === 'sum';
    if (!(inner instanceof LeanProperty || inner instanceof LeanGet || transposeSum)) return;
    if (transposeSum && node.latexParenRequired()) return;
    let suffix = '.' + field.text;
    if (transposeSum && parent.parent instanceof LeanProperty && parent.parent.lhs === parent &&
        parent.parent.fieldName === 'log') suffix += '.log';
    const before = String(node).replace(/\s+/g, ' ').trim() + suffix;
    const after = String(inner).replace(/\s+/g, ' ').trim() + suffix;
    ctx.warnAst('paren-redundant-proj', node,
        `\`${before}\` can be simplified to \`${after}\``,
        1);
}

/**
 * `⟨i, by ⏎ …⟩` / `⟨by ⏎ …, _⟩`: a multi-line tactic block is not allowed as a
 * direct constructor argument inside `⟨…⟩`. Pull it into a separate `have` and
 * pass the resulting name, or make it a one-liner. Parenthesized `(by ⏎ …)` is
 * owned by `paren-by-multiline`; nested brackets are visited separately.
 */
function angleByMultiline(sink, node) {
    const { LeanAngleBracket, LeanArgsCommaSeparated, LeanBy } = Lean.classes;
    if (!(node instanceof LeanAngleBracket)) return;
    const arg = node.arg;
    const args = arg instanceof LeanArgsCommaSeparated ? arg.args ?? [] : [arg];
    for (const a of args) {
        if (!(a instanceof LeanBy) || !String(a).includes('\n')) continue;
        sink.warnAst('angle-by-multiline', a,
            'multi-line tactic block inside `⟨…⟩` is not allowed (`⟨by multiline_tactics, _⟩` / `⟨_, by multiline_tactics⟩`): prove it in a separate `have` and pass the name, or make it a one-liner',
            2);
    }
}


/**
 * Binder / type ascription whose type is a bare ASCII number-type name:
 * `(s : Real)` / `{n : Nat}` / `(0 : Int)` → prefer Unicode `ℝ` / `ℕ` / `ℤ` / `ℚ` / `ℂ` / `ℝ*`.
 * Only when the ascription type is exactly that token (not `Real → Real`, `Set Real`, `Real.chiSquare`,
 * `import Real.…`, or `open Real`). ENNReal also uses ℝ₊ in compound types.
 */
const ASCII_TYPE = Object.freeze({
    Nat: 'ℕ',
    Int: 'ℤ',
    Rat: 'ℚ',
    Real: 'ℝ',
    Complex: 'ℂ',
    Hyperreal: 'ℝ*',
});

/** Check the nearest enclosing type annotation or assignment boundary. */
function inTypeAnnotation(node) {
    const { LeanColon, LeanAssign, Lean_rightarrow, LeanCond, LeanBrace } = Lean.classes;
    const parent = node.parent;
    if (!parent || parent instanceof LeanAssign) return false;
    if (parent instanceof LeanColon) return parent.rhs === node;
    if (parent instanceof Lean_rightarrow) return true;
    if (parent instanceof LeanCond && parent.parent instanceof LeanBrace) return parent.lhs === node;
    return inTypeAnnotation(parent);
}

function preferUnicodeType(ctx, node) {
    const { LeanColon, LeanToken, LeanParenthesis, LeanBrace, LeanProperty } = Lean.classes;
    if (node instanceof LeanToken && node.text === 'ENNReal') {
        if (!(node.parent instanceof LeanProperty) && inTypeAnnotation(node)) {
            ctx.warnAst('prefer-unicode-type', node, 'write `ℝ₊` in place of `ENNReal`', 1);
        }
        return;
    }
    if (!(node instanceof LeanParenthesis || node instanceof LeanBrace)) return;
    const colon = node.arg;
    if (!(colon instanceof LeanColon)) return;
    const ty = colon.rhs;
    if (!(ty instanceof LeanToken)) return;
    const uni = ASCII_TYPE[ty.text];
    if (!uni) return;
    const shown = quote(node, 80, 1);
    const open = node instanceof LeanBrace ? '{' : '(';
    const close = node instanceof LeanBrace ? '}' : ')';
    const lhs = String(colon.lhs).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
    const suggest = `${open}${lhs} : ${uni}${close}`;
    ctx.warnAst('prefer-unicode-type', node,
        `\`${shown}\` → \`${suggest}\`: prefer Unicode type in binder / ascription`,
        1);
}

/** does the reprint hold a space outside brackets/parentheses (an application or infix operand)? */
function hasTopLevelSpace(text) {
    let depth = 0;
    for (const c of String(text ?? '')) {
        if ('([{⟨'.includes(c)) depth++;
        else if (')]}⟩'.includes(c)) depth--;
        else if (c === ' ' && depth <= 0) return true;
    }
    return false;
}

const SUPERSCRIPT_POW = { 2: '²', 3: '³', 4: '⁴' };

/**
 * `prefer-unicode-pow`: `x ^ 2` / `x ^ 3` / `x ^ 4` → `x²` / `x³` / `x⁴`. The exponent must be the
 * literal `2` / `3` / `4` (parentheses allowed). The base must be one term: postfix `²` binds to the
 * last atom, so `f x ^ 2` is skipped (`f x²` would be `f (x²)`). Not an AGENTS.md rule (user request).
 */
function preferUnicodePow(ctx, node) {
    const { LeanPow, LeanToken } = Lean.classes;
    if (!(node instanceof LeanPow)) return;
    const exp = unwrapParens(node.rhs);
    if (!(exp instanceof LeanToken)) return;
    const sup = SUPERSCRIPT_POW[exp.text];
    if (!sup) return;
    const base = String(node.lhs ?? '').replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
    if (!base || hasTopLevelSpace(base)) return;
    const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
    ctx.warnAst('prefer-unicode-pow', node,
        `\`${show(`${base} ^ ${exp.text}`)}\` → \`${show(base + sup)}\`: write \`… ^ ${exp.text}\` with the postfix \`${sup}\``,
        1);
}

/**
 * `literal-comparison`: put a decimal literal on the right of a value whose
 * path is already expressive (`1 < ∛(f x)³` → `∛(f x)³ > 1`,
 * `1 ≤ √x + √y` → `√x + √y ≥ 1`), but on the left of a complex binary/function
 * value (`x + y ≥ 1` → `1 ≤ x + y`, `bfn x y ≥ 0` → `0 ≤ bfn x y`).
 *
 * `isComplexBinaryNode` follows `Bfn(left)(right)`: the base case requires a
 * nonconstant left path and a right path of exactly `_`; the recursive case
 * checks either side. Thus `x + y` is complex, while `√x + √y` (`Sqrt_` on the
 * right), `x + 1` (`1`), and `0 + y` (constant left) are not. Named binary
 * applications and big operators use the same test; anonymous local heads
 * (`f x y`) do not supply a `Bfn` path. Property/index access is unary
 * projection, and ascription types are ignored.
 *
 * `=` keeps the earlier `0 = B v v` normalization, including anonymous
 * multi-argument applications; `≠`, filtered relations (`≤ᵐ[μ]`), and relations
 * without a reversed glyph stay out. Only lemma/theorem signatures are
 * inspected. Warn only; the source is not rewritten.
 * Not an AGENTS.md rule (user request via Random).
 */
const FLIP_COMPARISON = { '≤': '≥', '≥': '≤', '<': '>', '>': '<' };
const NOT_A_VALUE = new Set(['this', '_']);

function pathRegexOf(node) {
    if (!node || typeof node.toJSON !== 'function') return null;
    return json2regex(node.toJSON());
}

/** A constant has a path with no variable hole (`0`, `1`, `π`, `√2`, …). */
function isConstantPath(node) {
    const regex = pathRegexOf(node);
    return regex !== null && regex !== '_' && !regex.includes('_');
}

/**
 * Whether a binary/function node still needs the literal on its left because
 * its path cannot describe the right operand. For `Bfn(left)(right)`:
 *   - base: `left` is not constant and `right` has path `_`;
 *   - recursive: either side contains a complex binary node.
 * `√x + √y` is therefore not complex: its right path is `Sqrt_`, giving a
 * expressive `AddSqrtS` / `Add_Sqrt` token, while `x + y` ends in `_`.
 */
function isComplexBinaryNode(node, legacyEquality = false) {
    const {
        LeanBinary, LeanArgsSpaceSeparated, LeanBigOperator, LeanColon,
        LeanProperty, LeanGet,
    } = Lean.classes;
    if (!node || typeof node !== 'object') return false;
    // The type in `(value : Type)` is not part of the value's operation structure.
    if (node instanceof LeanColon) return isComplexBinaryNode(node.lhs, legacyEquality);
    // `LeanProperty` (`x.foo`) and `LeanGet` (`x[i]`) inherit LeanBinary but
    // are unary projection/indexing syntax, not binary nodes.
    const projectionOrIndex = node instanceof LeanProperty || node instanceof LeanGet;
    const infixBinary = !projectionOrIndex && node instanceof LeanBinary;
    const application = node instanceof LeanArgsSpaceSeparated && (node.args?.length ?? 0) >= 2;
    const bigOperator = node instanceof LeanBigOperator;

    if (legacyEquality) {
        // Preserve the old `0 = B v v` / `0 = x + y` behavior: any infix binary
        // node, or an application with a head and at least two arguments,
        // qualifies. Named one-argument functions and big operators do not
        // gain new equality warnings.
        if (infixBinary) return true;
        if (application && node.args.length >= 3) return true;
        for (const child of node.args || []) {
            if (isComplexBinaryNode(child, true)) return true;
        }
        return false;
    }

    // `Nat.succ n` / `f x` are unary applications, not `Bfn(_)(_)`; inspect
    // their argument only when it itself contains a complex binary node.
    if (application && node.args.length === 2) {
        return isComplexBinaryNode(node.args[1]);
    }

    if (bigOperator) {
        // Binder/domain (`i : Fin n`, `i ∈ s`) is invisible to the path. Only
        // the body (args[1], when a binder slot exists) matters.
        const body = node.args?.length > 1 ? node.args[1] : node.args?.[0];
        if (pathRegexOf(body) === '_') return true;
        return isComplexBinaryNode(body);
    }

    if (infixBinary || application) {
        let left;
        let right;
        let namedHead = true;
        if (application && !infixBinary) {
            // `Bfn a xy`: args = [Bfn, a, xy]. The head is the function name,
            // while `a` and `xy` are the binary node's two operands.
            namedHead = pathRegexOf(node.args[0]) !== '_';
            left = node.args[1];
            right = node.args[node.args.length - 1];
        } else {
            left = node.lhs;
            right = node.rhs;
        }
        if (namedHead && left && !isConstantPath(left) && pathRegexOf(right) === '_') return true;
        if (left && isComplexBinaryNode(left)) return true;
        if (right && isComplexBinaryNode(right)) return true;
        // Applications with more than two explicit arguments can hide a
        // complex node in a middle argument too.
        if (application && !infixBinary) {
            for (const child of node.args.slice(2, -1)) {
                if (isComplexBinaryNode(child)) return true;
            }
        }
        return false;
    }

    // Look through unary wrappers and parentheses to nested binary nodes.
    for (const child of node.args || []) {
        if (isComplexBinaryNode(child)) return true;
    }
    return false;
}

function contain_binary_operator_or_function(node) {
    return isComplexBinaryNode(node);
}

function literalComparison(ctx, node) {
    const { LeanRelational, LeanToken } = Lean.classes;
    if (!(node instanceof LeanRelational) || node.superscript) return;
    const flip = FLIP_COMPARISON[node.operator] ?? (node.operator === '=' ? '=' : null);
    if (!flip) return;
    // In `1 < x < 2`, the outer node has the inner relation as its LHS and the
    // inner node has a relational parent. Rewriting either link changes the
    // chain's grouping, so leave the whole chain alone.
    let parent = node.parent;
    while (parent && Lean.classes.LeanParenthesis && parent instanceof Lean.classes.LeanParenthesis) {
        parent = parent.parent;
    }
    const nestedRelation = [node.lhs, node.rhs]
        .some((side) => unwrapParens(side) instanceof LeanRelational);
    if (nestedRelation || parent instanceof LeanRelational) return;

    const lhs = unwrapParens(node.lhs);
    const rhs = unwrapParens(node.rhs);
    const lhsLiteral = lhs instanceof LeanToken && /^\d+$/.test(lhs.text) ? lhs.text : null;
    const rhsLiteral = rhs instanceof LeanToken && /^\d+$/.test(rhs.text) ? rhs.text : null;
    if (lhsLiteral && rhsLiteral) return;

    if (lhsLiteral) {
        if (rhs instanceof LeanToken && NOT_A_VALUE.has(rhs.text)) return;
        const equality = node.operator === '=';
        // Equality retains its broader multi-argument application test;
        // inequalities use the path-token-sensitive predicate.
        if (equality
            ? !isComplexBinaryNode(rhs, true)
            : contain_binary_operator_or_function(rhs)) return;
        const valueText = String(rhs).trim();
        if (!valueText) return;
        ctx.warnAst('literal-comparison', node,
            `\`${lhsLiteral} ${node.operator} ${valueText}\` → \`${valueText} ${flip} ${lhsLiteral}\`: write comparisons as \`(value operator digit)\`; put the value before the operator and the digit after it`,
            2);
        return;
    }

    if (rhsLiteral && node.operator !== '=') {
        if (!contain_binary_operator_or_function(node.lhs)) return;
        const valueText = String(node.lhs ?? '').trim();
        if (!valueText) return;
        ctx.warnAst('literal-comparison', node,
            `\`${valueText} ${node.operator} ${rhsLiteral}\` → \`${rhsLiteral} ${flip} ${valueText}\`: put the constant on the left and reverse the relation, so the constant is retained in the lemma path instead of being dropped from a long LHS token`,
            2);
    }
}

/**
 * `range-binder`: a `Finset.range` binder is written with the `<` binder, for big operators and for
 * quantifiers:
 *
 *   ∑ i ∈ Finset.range n, f i  →  ∑ i < n, f i      (likewise `∏`, `⋃`, `⋂`, `⨆`, `⨅`)
 *   ∀ i ∈ Finset.range n, P i  →  ∀ i < n, P i      (likewise `∃`, `∃!`)
 *
 * The `<` form is real notation on both sides: Mathlib's `processBigOpBinder`
 * (`Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean`) maps the big-operator `<` binder to
 * `Finset.Iio n` (and `≤` to `Iic`, …), Lean core's `binderPred` notation
 * (`Init/BinderPredicates.lean`) gives `∀ x < n, …` / `∃ x < n, …` their implication / conjunction
 * form, and Mathlib's `∃!` notation (`Mathlib/Basic/ExistsUnique.lean`) supports any
 * `binder_predicate`, so all of `∑` / `∏` / `⋃` / `⋂` / `⨆` / `⨅` / `∀` / `∃` / `∃!` are covered.
 *
 * WARNING ONLY, no `--fix`: the `<` form is only propositionally equal to the `Finset.range` form,
 * never `rfl`, so a syntax-only rewrite changes the elaborated term and can break proofs:
 * - big operator: `<` elaborates to `Finset.Iio n`, and `Nat.Iio_eq_range : Iio n = range n` is
 *   propositional, so e.g. `rw [AddSumS]` on a lemma stated with `range` finds no occurrence after
 *   the rewrite; converting needs `simp only [Nat.Iio_eq_range]` before the `rw`.
 * - quantifier: `∀ x ∈ s` is membership form (an explicit `→`), `∀ x < n` is implication form; a
 *   proof that feeds the hypothesis to a lemma expecting `∀ x ∈ s` (e.g. `Finset.sum_congr rfl h`)
 *   needs a bridge such as `fun i hi => h i (by simpa using hi)`.
 *
 * Only a literal `Finset.range <arg>` binder set is matched (also the unqualified `range <arg>`): a
 * set difference (`Finset.range n \ {i}`), `Ico` / `Iic` / `Ioi`, `Set.range`, and `Finset.range`
 * used as a plain term are not flagged. `∑'` (tsum) and `∫` are excluded because their notation has
 * no `<` binder, so the suggestion would not parse. Not an AGENTS.md rule (user request).
 */
const RANGE_BINDER_OPS = new Set(['∑', '∏', '⋃', '⋂', '⨆', '⨅', '∀', '∃', '∃!']);

/** the argument of `Finset.range n` / `range n` (one parenthesis pair peeled), or null */
function rangeBinderArgument(node) {
    const { LeanParenthesis, LeanArgsSpaceSeparated, LeanProperty, LeanToken } = Lean.classes;
    const peel = (n) => {
        let x = n;
        while (x instanceof LeanParenthesis) x = x.arg ?? x.args?.[0];
        return x;
    };
    const app = peel(node);
    if (!(app instanceof LeanArgsSpaceSeparated) || app.args.length !== 2) return null;
    const head = peel(app.args[0]);
    const isRange =
        (head instanceof LeanToken && head.text === 'range') ||
        (head instanceof LeanProperty &&
            head.lhs instanceof LeanToken && head.lhs.text === 'Finset' &&
            head.rhs instanceof LeanToken && head.rhs.text === 'range');
    return isRange ? peel(app.args[1]) : null;
}

/** binder slots of a big operator / quantifier: `i ∈ s`, or a group `(i ∈ s) (j ∈ t)` */
function* binderSlots(bound) {
    const { LeanParenthesis, LeanBrace, LeanBracket, LeanArgsSpaceSeparated } = Lean.classes;
    if (!bound) return;
    if (bound instanceof LeanArgsSpaceSeparated) {
        for (const part of bound.args) {
            if (isTrivia(part)) continue;
            yield* binderSlots(part);
        }
        return;
    }
    if (bound instanceof LeanParenthesis || bound instanceof LeanBrace || bound instanceof LeanBracket) {
        yield* binderSlots(bound.arg ?? bound.args?.[0]);
        return;
    }
    yield bound;
}

function rangeBinder(ctx, node) {
    const { LeanBigOperator, Lean_in } = Lean.classes;
    if (!(node instanceof LeanBigOperator)) return;
    const op = node.operator;
    if (!RANGE_BINDER_OPS.has(op)) return;
    const hits = [];
    for (const slot of binderSlots(node.bound)) {
        if (!(slot instanceof Lean_in)) continue;
        const arg = rangeBinderArgument(slot.rhs);
        if (arg) hits.push({ slot, arg });
    }
    if (!hits.length) return;
    // lean.js does not lex `"…"` as a string literal, so text inside a string parses as code (a
    // `"∑ i ∈ Finset.range n, f i"` mention reaches the tree as a big operator whose reprint keeps
    // the closing quote: `∑ i ∈ Finset.range n, f i "`). Such a reprint contains `"`; a real binder
    // written by hand does not, so skip those parser artifacts. (Mentions in comments are comment
    // nodes already, never big operators / quantifiers.)
    if (String(node).includes('"')) return;
    const norm = (s) => s.replace(/\s+/g, ' ').replace(/^\s+|\s+$/g, '');
    const before = norm(String(node.bound));
    let after = before;
    for (const { slot, arg } of hits) {
        const from = norm(String(slot));
        const to = `${norm(String(slot.lhs))} < ${norm(String(arg))}`;
        if (after.includes(from)) after = after.replace(from, to);
    }
    // quote just the operator + binder (not the whole body: the body may be formatted over several lines,
    // and the truncated one-line reprint of the full statement is often not findable in the source).
    // `sequential` finds the n-th identical spelling in the comment/string-blanked source: the tree is in
    // source order, so a file with many equal `∑ k ∈ Finset.range (m + 1)` binders still gets correct lines.
    ctx.warnAst('range-binder', node,
        `\`${op} ${before}\` → \`${op} ${after}\`: a \`Finset.range\` binder is written with \`<\``,
        1, null, `${op} ${before}`, null, true);
}

/**
 * `(h : (T))`: the type of an explicit binder is already a complete term; an outer parenthesis
 * pair around it is redundant against the binder's closing `)` (`(hMs : (sup[…] e < ∞))` →
 * `(hMs : sup[…] e < ∞)`). Keep ascriptions `(e : τ)`, tuples, and `·` sections. Not an AGENTS.md
 * rule (user request).
 */
function parenRedundantType(ctx, node) {
    const { LeanParenthesis, LeanColon } = Lean.classes;
    if (!(node instanceof LeanParenthesis)) return;
    const colon = node.parent;
    // binder `(names : type)` — the type node is this parenthesis
    if (!(colon instanceof LeanColon) || colon.rhs !== node) return;
    if (!(colon.parent instanceof LeanParenthesis)) return;
    // `(h : (e : τ))` / `(h : (⟨…⟩ : τ))` — ascription needs the paren pair
    if (node.arg instanceof LeanColon) return;
    // tuples `(a, b)` / cdot sections `(· + 1)`
    if (typeof node.latexParenRequired === 'function' && node.latexParenRequired()) return;
    const inner = String(node.arg).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
    const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
    ctx.warnAst('paren-redundant-type', node,
        `\`(${show(inner)})\` → \`${show(inner)}\`: redundant parentheses around binder type`,
        1);
}


/**
 * `((i : ℕ) - (∑ t ∈ s, d t))` / `a - (∏ …)`: parentheses wrapping a ∑/∏ that is already the
 * entire RHS of binary `-` are redundant — the binder scopes the body, and `-`'s RHS is the
 * whole big operator (`a - ∑ t ∈ s, d t`). Do NOT warn for `(∑ …) + d k`: dropping those parens
 * can change meaning (`∑ …, d t + d k`). Not an AGENTS.md rule (user request via Matrix/Body).
 */
function parenRedundantSumSub(ctx, node) {
    const { LeanParenthesis, LeanSub, Lean_sum, Lean_prod } = Lean.classes;
    if (!(node instanceof LeanParenthesis)) return;
    const inner = node.arg;
    if (!(inner instanceof Lean_sum || inner instanceof Lean_prod)) return;
    const parent = node.parent;
    // only the RHS of binary `-` (never `+` / `*` / LHS)
    if (!(parent instanceof LeanSub) || parent.rhs !== node) return;
    if (typeof node.latexParenRequired === 'function' && node.latexParenRequired()) return;
    const text = String(inner).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
    const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
    ctx.warnAst('paren-redundant-sum-sub', node,
        `\`(${show(text)})\` → \`${show(text)}\`: parentheses around ∑/∏ on the RHS of \`-\` are redundant`,
        1);
}


/**
 * `((a - b) ^ 2)` / `((a + b) ^ n)`: outer parentheses around a `^` whose base is already
 * parenthesized are redundant whenever the parent does not need them for precedence
 * (sum body, `*`/`/`/`+`/`-` operand, relational side, ...). Keep them as an application
 * argument (`f ((a - b) ^ 2)`), property base (`((a - b) ^ 2).foo`), GetElem base,
 * nested-pow LHS (`((a - b) ^ 2) ^ 3`), or the left operand of `@`
 * (`((γ * ℓ) ^ id) @ r`). `^` is `infixr:80` and `@` is `infixl:70`, so dropping the
 * outer parens parses as `(γ * ℓ) ^ (id @ r)`. Fisher imply / SB pattern. Not an
 * AGENTS.md rule (user request via Random / @js).
 */
function parenRedundantPow(ctx, node) {
    const {
        LeanParenthesis, LeanPow, LeanArgsSpaceSeparated, LeanProperty,
        LeanGet, LeanGetElemQue, LeanGetElemQuote, LeanColon, LeanMatMul,
    } = Lean.classes;
    if (!(node instanceof LeanParenthesis)) return;
    const pow = node.arg;
    if (!(pow instanceof LeanPow)) return;
    // base already parenthesized: ((sub) ^ 2); bare (x ^ 2) stays quiet
    if (!(pow.lhs instanceof LeanParenthesis)) return;
    if (typeof node.latexParenRequired === 'function' && node.latexParenRequired()) return;
    const parent = node.parent;
    // `((base) ^ exp) arg` -- application binds tighter than `^`, so the outer parens
    // keep `arg` out of the exponent (`((γ * ℓ) ^ (id : ℕ → ℕ)) k`).
    // `f ((a - b) ^ 2)` -- juxtaposition argument also needs the paren.
    if (parent instanceof LeanArgsSpaceSeparated) return;
    // ((a - b) ^ 2).foo
    if (parent instanceof LeanProperty && parent.lhs === node) return;
    // ((a - b) ^ 2)[i]
    if (parent instanceof LeanGet && parent.lhs === node) return;
    if (LeanGetElemQue && parent instanceof LeanGetElemQue && parent.lhs === node) return;
    if (LeanGetElemQuote && parent instanceof LeanGetElemQuote && parent.args?.[0] === node) return;
    // ((a - b) ^ 2) ^ 3 -- right-assoc without paren
    if (parent instanceof LeanPow && parent.lhs === node) return;
    if (parent instanceof LeanColon) return;
    // ((γ * ℓ) ^ id) @ r — outer parens keep `@` outside the power
    if (parent instanceof LeanMatMul && parent.args[0] === node) return;
    const text = String(pow).replace(/^\s+|\s+$/g, '').replace(/\s+/g, ' ');
    const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
    ctx.warnAst('paren-redundant-pow', node,
        `\`(${show(text)})\` → \`${show(text)}\`: outer parentheses around \`… ^ …\` are redundant`,
        1);
}

/**
 * Needless parentheses around an arithmetic operand when dropping them does not change the
 * parse (`(μ * Δx) * (∂[t, t] u t x)` → `μ * Δx * ∂[t, t] u t x`).
 *
 * - Parent is a binary `LeanArithmetic` (`*`, `/`, `+`, `-`, `^`, …).
 * - Also handles a direct endpoint of a slice colon chain (`A[((e)):n]`,
 *   `A[lo:((e)):step]`, comma-index slices): re-parse the slice index with the pair removed
 *   and drop it only when the AST shape is unchanged. `.toNat` / GetElem bases have
 *   `LeanProperty` / `LeanGet` parents and keep their parentheses.
 * - Also handles the whole arithmetic RHS of a `let` binding (`let x := ((e))`):
 *   re-parse the enclosing `let` with the pair removed and require the same tree shape.
 * - Skip ascriptions `(e : τ)`, tuples, `·` sections (`latexParenRequired`).
 * - Child arithmetic with strictly higher priority: both sides (`(a * b) + c`, `a + (b * c)`).
 * - Same priority, left-assoc (`*`/`/`/`+`/`-`): only the LHS (`(a * b) * c`; not `a * (b * c)`).
 * - Same priority, right-assoc (`^`): only the RHS (`a ^ (b ^ c)`).
 * - `Lean_partial`: only as the RHS of `*`/`/` (LHS would swallow the operator into the partial
 *   scope: `∂[t] u * μ` ≠ `(∂[t] u) * μ`).
 * - Space-separated application: both sides of `*`/`/` (`(f x) * g`, `f * (g x)`).
 * - Plain `×` is Lean `infixr:35`, but `Lean_times` is priority 72, so a term reparse
 *   treats `×` as tighter than `+`/`*`. Keep parentheses when a `×` is the operand of
 *   a different operator: `(a × b) + c` is not `a × b + c`, and `a + (b × c)` is not
 *   `a + b × c`. A `×` chain is right-associative, so
 *   `(ℕ → ℝ) × ((ℕ → 𝒮) × (ℕ → 𝒜))` is `(ℕ → ℝ) × (ℕ → 𝒮) × (ℕ → 𝒜)`.
 * - Skip repo `⬝ᵥ` (`Dot.dot` via `pathDotV` / `infixl:72 (priority := 2000)`, Mathlib `dotProduct` fallback)
 *   as the parent or the parenthesized child (Random / importance_sampling: dropping those parens does not compile).
 * - Skip when the parenthesized child's right spine ends at `fun` (the lambda would swallow
 *   a following `=`, `|`, or `:=`).
 * - Skip parens around a `•` (`SMul` / `Lean_bullet`, priority 73) that is the
 *   numerator of `/` (priority 70): dropping them previously broke `field_simp` in
 *   `is_weight_eq_score` (Random / importance_sampling).
 *
 * Not an AGENTS.md rule (user request via Hyperreal / Body).
 */
/** Repo `⬝ᵥ` (`Dot.dot`): `pathDotV` in `Instance/Data/Vector/Basic/Dot.lean` tries `Dot.dot` first
 * (path tsums, no `Fintype`), then falls back to Mathlib `dotProduct`. Also
 * `infixl:72 (priority := 2000) " ⬝ᵥ " => Dot.dot`. Not a `*`/`+`-style operator for this rule. */
function isPlainTimes(node) {
    const { Lean_times } = Lean.classes;
    // `×ˢ` / `×ₖ` carry a script and are not Lean's `infixr:35` product.
    return !!Lean_times && node instanceof Lean_times && !node.subscript && !node.superscript;
}

function isDotV(node) {
    const { Lean_cdotp } = Lean.classes;
    return !!Lean_cdotp && node instanceof Lean_cdotp && node.subscript === 'ᵥ';
}

/** `•` (`SMul`): `Lean_bullet`, priority 73. */
function isSMul(node) {
    const { Lean_bullet } = Lean.classes;
    return !!Lean_bullet && node instanceof Lean_bullet;
}

/** `∑` / `∑'` / `∏` (and tsum/tprod variants): the binder comma swallows following `+` / `-`. */
function isBigOp(node) {
    const { Lean_sum, Lean_prod, Lean_tsum, Lean_tprod } = Lean.classes;
    if (!node) return false;
    if (Lean_sum && node instanceof Lean_sum) return true;
    if (Lean_prod && node instanceof Lean_prod) return true;
    if (Lean_tsum && node instanceof Lean_tsum) return true;
    if (Lean_tprod && node instanceof Lean_tprod) return true;
    return false;
}

/** Parenthesized arith whose operands are (or unwrap to) big operators. */
function arithContainsBigOp(node) {
    const { LeanParenthesis, LeanArithmetic } = Lean.classes;
    const seen = new Set();
    const walk = (n) => {
        if (!n || seen.has(n)) return false;
        seen.add(n);
        if (n instanceof LeanParenthesis) return walk(n.arg);
        if (isBigOp(n)) return true;
        if (n instanceof LeanArithmetic) return walk(n.lhs) || walk(n.rhs);
        return false;
    };
    return walk(node);
}

/** Right spine ends at `fun`: dropping parens lets the lambda swallow following `=`, `|`, `:=`. */
function rightSpineEndsWithFun(node) {
    const { LeanArithmetic, LeanParenthesis, LeanFun } = Lean.classes;
    for (let n = node; n; ) {
        if (LeanFun && n instanceof LeanFun) return true;
        if (n instanceof LeanParenthesis) { n = n.arg; continue; }
        if (n instanceof LeanArithmetic && n.rhs != null) { n = n.rhs; continue; }
        return false;
    }
    return false;
}

/**
 * Structural equality of two parse trees, ignoring `LeanParenthesis` wrappers (parentheses never
 * change the shape of the parse; they only record that the source had them).
 */
function sameShape(a, b) {
    const { LeanParenthesis, LeanToken } = Lean.classes;
    let x = a;
    let y = b;
    while (x instanceof LeanParenthesis) x = x.arg;
    while (y instanceof LeanParenthesis) y = y.arg;
    if (x === y) return true;
    if (!x || !y || typeof x !== 'object' || typeof y !== 'object') return false;
    if (x.constructor?.name !== y.constructor?.name) return false;
    if (x instanceof LeanToken) return x.text === y.text;
    // scalar flags that change the printed operator (`ᵥ*`, `×ₖ`, `⊗ₘ`, …)
    for (const k of ['subscript', 'superscript', 'modifier', 'isLeftSubscript'])
        if ((x[k] ?? null) !== (y[k] ?? null)) return false;
    const ax = Array.isArray(x.args) ? x.args : [];
    const ay = Array.isArray(y.args) ? y.args : [];
    if (ax.length !== ay.length) return false;
    for (let i = 0; i < ax.length; i++) if (!sameShape(ax[i], ay[i])) return false;
    return true;
}

/**
 * `∀ (k : ℕ), p k` → `∀ k : ℕ, p k`, and likewise `∃ (k : ℕ), p k` → `∃ k : ℕ, p k`
 * and `fun (k : ℕ) => k` → `fun k : ℕ => k`: a single explicitly typed binder needs no
 * parentheses — `∀` / `∃` bind the annotation up to the comma, and `fun` up to `=>`.
 * Only the single-binder form is rewritten: `∀ (x : α) (y : β), b` / `∃ (x : α) (y : β), p` /
 * `fun (x : α) (y : β) => b` must keep their parens (dropping them changes the parse,
 * `α y : β`), so a multi-binder `LeanArgsSpaceSeparated` is left alone.
 * `∀ (x y : α), b` is one binder group and becomes `∀ x y : α, b`.
 * Untyped binders and binders with `∈` are out of scope. Not an AGENTS.md rule (user request).
 */
function parenRedundantBinder(ctx, node) {
    const { Lean_forall, Lean_exists, LeanFun, LeanParenthesis, LeanColon, LeanArgsSpaceSeparated, LeanRightarrow } = Lean.classes;
    let bound;
    // `∀` / `∃` keep the binder in `bound`; a lambda keeps it on the left of its arrow
    if (node instanceof Lean_forall || node instanceof Lean_exists) bound = node.bound;
    else if (node instanceof LeanFun) {
        const arrow = node.arg;
        if (!(arrow instanceof LeanRightarrow)) return;
        bound = arrow.lhs;
    } else return;
    // exactly one binder, written `(names : type)`; several binder groups (`∀ (x : α) (y : β)`)
    // are a LeanArgsSpaceSeparated and stay parenthesized
    if (!(bound instanceof LeanParenthesis)) return;
    const colon = bound.arg;
    if (!(colon instanceof LeanColon)) return;
    // Ordinary and quoted identifiers can both form a single binder group.
    const names = colon.lhs instanceof LeanArgsSpaceSeparated ? colon.lhs.args : [colon.lhs];
    if (!names.length || !names.every(n => scopedIdentifier(n) != null)) return;
    if (typeof bound.latexParenRequired === 'function' && bound.latexParenRequired()) return;
    const full = String(node).replace(/\s+$/, '');
    const boundText = String(bound);
    const at = full.indexOf(boundText);
    // the reprint must show the binder verbatim, or the suggestion cannot be spelled exactly
    if (at < 0) return;
    const before = full.replace(/\s+/g, ' ').trim();
    const after = (full.slice(0, at) + String(colon) + full.slice(at + boundText.length)).replace(/\s+/g, ' ').trim();
    const show = (s) => (s.length > 80 ? `${s.slice(0, 77)}…` : s);
    ctx.warnAst('paren-redundant-binder', node,
        `\`${show(before)}\` → \`${show(after)}\`: redundant parentheses around a typed binder`,
        2);
}

/**
 * Is `colon` a slice index colon (`A[lo:hi]`, `A[lo:hi:step]`, `A[i, lo:hi]`,
 * or an explicit-bounds quote), as opposed to a type ascription?
 */
function isSliceIndexColon(colon) {
    const {
        LeanColon, LeanGet, LeanGetElemQuote,
        LeanArgsCommaSeparated,
    } = Lean.classes;
    let top = colon;
    while (top.parent instanceof LeanColon && top.parent.lhs === top) top = top.parent;
    const p = top.parent;
    const holdsIndex = (holder, index) =>
        (holder instanceof LeanGet && holder.rhs === index) ||
        (LeanGetElemQuote && holder instanceof LeanGetElemQuote && holder.args?.[1] === index);
    if (holdsIndex(p, top)) return true;
    return p instanceof LeanArgsCommaSeparated &&
        p.args.includes(top) && holdsIndex(p.parent, p);
}

/** Reprint a slice-colon chain with one endpoint replaced. */
function sliceColonWithReplacement(top, parent, node, replacement) {
    const { LeanColon } = Lean.classes;
    if (top === parent) {
        const lhs = parent.lhs === node ? replacement : String(parent.lhs);
        const rhs = parent.rhs === node ? replacement : String(parent.rhs);
        return `${lhs}:${rhs}`;
    }
    if (top instanceof LeanColon) {
        return `${sliceColonWithReplacement(top.lhs, parent, node, replacement)}:${String(top.rhs)}`;
    }
    return String(top);
}

function parenRedundantArith(ctx, node, parseEditedTerm) {
    const {
        LeanParenthesis, LeanArithmetic, LeanBigOperator, LeanDiv, LeanColon,
        LeanGet, LeanAssign, LeanLet, Lean_sqrt, LeanPow, LeanUnaryArithmeticPost,
        LeanNeg, LeanPlus,
    } = Lean.classes;
    if (!(node instanceof LeanParenthesis)) return;
    const arg = node.arg;
    const parent = node.parent;
    if (parent instanceof Lean_sqrt) {
        const group = parent.parent;
        const power = group?.parent;
        if (group instanceof LeanParenthesis && power instanceof LeanUnaryArithmeticPost && isBareName(arg)) {
            ctx.warnAst('paren-redundant-arith', power,
                'Parentheses around the atomic square-root argument are redundant inside the grouped power',
                1, null, null, { fix: { text: String(power), mode: 'sqrt-argument' } });
        }
        return;
    }
    if (typeof node.latexParenRequired === 'function' && node.latexParenRequired()) return;
    // `(μ : ℝ*)` ascriptions stay
    if (arg instanceof LeanColon) return;
    // Unary prefix: `-(∞)` → `-∞`; keep `-(a + b)` (`-a + b` is a different tree).
    if (parent instanceof LeanNeg || parent instanceof LeanPlus) {
        const op = parent.operator;
        const inner = String(arg).trim();
        if (!inner) return;
        const withoutParens = parseEditedTerm(`${op}${inner}`);
        if (!withoutParens || !sameShape(parent, withoutParens)) return;
        const text = inner.replace(/\s+/g, ' ');
        const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
        ctx.warnAst('paren-redundant-arith', node,
            `\`${op}(${show(text)})\` → \`${op}${show(text)}\`: parentheses are redundant after a prefix operator`,
            1, null, null, { fix: { text: String(node), mode: 'outer' } });
        return;
    }
    // `if` / `fun` / `let` / `match` / `by` / tuples: the extent of these forms is not captured by
    // the parser's arithmetic insert below, so keep the parens (also covers `(fun y => f y) - g`).
    const head = unwrapParens(arg);
    if (head && ASCRIPTION_KEEP_PARENS.has(head.constructor?.name || '')) return;
    // Slice endpoints: `A[((a - b) ⊔ c):n]` → `A[(a - b) ⊔ c:n]`. Only a direct endpoint
    // of a slice colon chain is considered; `.toNat` / GetElem bases have a `LeanProperty`
    // / `LeanGet` parent and keep their parentheses.
    if (parent instanceof LeanColon && (parent.lhs === node || parent.rhs === node) && isSliceIndexColon(parent)) {
        let top = parent;
        while (top.parent instanceof LeanColon && top.parent.lhs === top) top = top.parent;
        const parseIndex = (text) => {
            const parsed = parseEditedTerm(`__lint_slice__[${text}]`);
            return parsed instanceof LeanGet ? parsed.rhs ?? null : null;
        };
        const text = sliceColonWithReplacement(top, parent, node, String(arg));
        const parsed = parseIndex(text);
        if (!parsed || !sameShape(top, parsed)) return;
        const before = String(node).replace(/\s+/g, ' ').trim();
        const after = String(arg).replace(/\s+/g, ' ').trim();
        const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
        ctx.warnAst('paren-redundant-arith', node,
            `\`${show(before)}\` → \`${show(after)}\`: parentheses around a slice endpoint are redundant`,
            1, null, null, { fix: { text: String(node), mode: 'outer' } });
        return;
    }
    // Let-binding values: `let β ... := (((a - b) ⊔ c))` → `let β ... := ((a - b) ⊔ c)`.
    // Only a whole `let` RHS is considered; `.toNat` / property / GetElem bases have a
    // `LeanProperty` / `LeanGet` parent and keep their parentheses.
    if (parent instanceof LeanAssign && parent.rhs === node && parent.parent instanceof LeanLet) {
        if (!(head instanceof LeanArithmetic)) return;
        const owner = parent.parent;
        const ownerText = String(owner);
        const nodeText = String(node);
        const at = ownerText.lastIndexOf(nodeText);
        if (at < 0) return;
        const replacement = `${ownerText.slice(0, at)}${String(arg)}${ownerText.slice(at + nodeText.length)}`;
        const parsed = parseEditedTerm(replacement);
        if (!parsed || !sameShape(owner, parsed)) return;
        const before = nodeText.replace(/\s+/g, ' ').trim();
        const after = String(arg).replace(/\s+/g, ' ').trim();
        const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
        ctx.warnAst('paren-redundant-arith', node,
            `\`${show(before)}\` → \`${show(after)}\`: parentheses around a let value are redundant`,
            1, null, null, { fix: { text: nodeText, mode: 'outer' } });
        return;
    }
    if (!(parent instanceof LeanArithmetic)) return;
    // Parser priority 72 makes `×` look tighter than `+`/`*`. Lean's `×` is
    // `infixr:35`. Parentheses around a product stay when the parent is some
    // other operator. A product whose parent is itself `×` is the right-associated
    // chain: `(α) × ((β) × (γ))` is `(α) × (β) × (γ)`.
    if (isPlainTimes(head) && !isPlainTimes(parent)) return;
    // lean.js can attach a postfix power after the entire product in `a * (√(x))²`.
    // Keep the root grouped when dropping the pair would expose it to that power.
    if (head instanceof Lean_sqrt && (parent instanceof LeanPow ||
        (parent.rhs === node && parent.parent instanceof LeanUnaryArithmeticPost))) return;
    // `⬝ᵥ` is this repo's `Dot.dot` (`pathDotV` / `infixl:72`), not `*`/`+`. Parens around a
    // `⬝ᵥ` parent stay: a trailing `fun` in its RHS swallows following `=`, `|`, `:=`, and
    // `γ ^ range (k + 1) ⬝ᵥ v` takes `range (k + 1)` as the `Dot.dot` argument.
    // (A `⬝ᵥ` *operand* is handled by the `stack_priority` guard below plus the re-parse.)
    if (isDotV(parent)) return;
    if (rightSpineEndsWithFun(arg)) return;
    // Big-operator binder commas (`∑ x ∈ s, …`, `∑'`, `∏`) swallow following `+` / `-`.
    // The AST reprint often parenthesizes each sum (`((∑ …) - (∑ …))`) even when the source
    // only groups the whole difference, e.g. `|(∑ … - ∑ …) + …|`. Dropping those source
    // parens changes the parse; the reprint also fails `locate` (no source line).
    if (arithContainsBigOp(arg)) return;
    // unary arith (Neg/…) keep their operand grouping decisions elsewhere
    if (parent.lhs == null || parent.rhs == null) return;
    const onLhs = parent.lhs === node;
    const onRhs = parent.rhs === node;
    if (!onLhs && !onRhs) return;
    // Parens around a `•` (`SMul`) numerator of `/` are required in this repo:
    // dropping them previously broke `field_simp` in `is_weight_eq_score`
    // (Random / importance_sampling), even though `•` is priority 73 and `/` is 70.
    if (parent instanceof LeanDiv && onLhs && isSMul(arg)) return;

    // `∇[x] …` / `∂[t] …` / `∫ …` / `𝔼 …` term macros parse their body at a fixed precedence
    // (`term:67`), and `⬝ᵥ` is `infixl:72`: a following operator that binds tighter is swallowed
    // into them. This parser models that extent as `stack_priority`; keep the parens when the
    // operator (or, on the RHS, an ancestor that takes the parent as its LHS) outranks it.
    if (isDotV(head) || (LeanBigOperator && head instanceof LeanBigOperator)) {
        const sNode = head.stack_priority ?? head.constructor.input_priority ?? 100;
        const pOp = parent.constructor.input_priority ?? 0;
        if (pOp > sNode) return;
        const up = parent.parent;
        if (onRhs && up instanceof LeanArithmetic && up.lhs === parent && (up.constructor.input_priority ?? 0) > sNode) return;
    }

    // Parse the edited parent and compare it with the original AST node.
    // This covers repo term macros (`∇[x] …`, `∂[x] …`, `∑ …`), applications, and nested binary
    // chains without a precedence table, and stays conservative for lambdas / `if` / `let` / `match`.
    const op = parent.operator;
    if (typeof op !== 'string' || !op) return;
    const inner = String(arg).replace(/^\s+|\s+$/g, '');
    const parsedWithout = parseEditedTerm(`${onLhs ? inner : parent.lhs} ${op} ${onRhs ? inner : parent.rhs}`);
    if (!parsedWithout || !sameShape(parent, parsedWithout)) return;

    const text = inner.replace(/\s+/g, ' ');
    const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
    ctx.warnAst('paren-redundant-arith', node,
        `\`(${show(text)})\` → \`${show(text)}\`: parentheses are redundant here`,
        1, null, null, { fix: { text: String(node), mode: 'outer' } });
}

/**
 * `((expr) : Type)` → `(expr : Type)` and `((expr : Type))` → `(expr : Type)`:
 * parentheses around a fully parenthesized ascription are redundant. Conservative:
 * for the inner-value case the parens are only dropped when re-parsing
 * `(value : type)` reproduces the very same ascription, and the value is not a form
 * whose parens are load-bearing (lambda, `if`, `by`, tuple, structure literal, nested ascription,
 * match, `let`, `do`, `calc`, …). `(((e)) : T)` drops every inner pair. Not an AGENTS.md rule
 * (user request via Real / Softmax, Matrix).
 */
function parenRedundantAscription(ctx, node, parseEditedTerm) {
    const { LeanParenthesis, LeanColon } = Lean.classes;
    if (!(node instanceof LeanParenthesis)) return;
    if (node.arg instanceof LeanParenthesis && node.arg.arg instanceof LeanColon) {
        if (typeof node.latexParenRequired === 'function' && node.latexParenRequired()) return;
        const before = String(node);
        const after = String(node.arg);
        const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
        ctx.warnAst('paren-redundant-ascription', node,
            `\`${show(before)}\` → \`${show(after)}\`: outer parentheses around a type ascription are redundant`,
            1, null, null, { fix: { text: before, mode: 'outer' } });
        return;
    }
    const colon = node.arg;
    if (!(colon instanceof LeanColon)) return;
    const inner = colon.lhs;
    if (!(inner instanceof LeanParenthesis)) return;
    if (typeof inner.latexParenRequired === 'function' && inner.latexParenRequired()) return;
    const value = unwrapParens(inner);
    if (!value) return;
    if (ASCRIPTION_KEEP_PARENS.has(value.constructor?.name || '')) return;
    // re-parse the shortened spelling: it must still be the same ascription
    const type = String(colon.rhs);
    const parsed = unwrapParens(parseEditedTerm(`(${String(value)} : ${type})`));
    if (!(parsed instanceof LeanColon)) return;
    if (collapse(String(parsed.lhs)) !== collapse(String(value))) return;
    if (collapse(String(parsed.rhs)) !== collapse(type)) return;
    const before = `(${String(inner)} : ${type})`;
    const after = `(${String(value)} : ${type})`;
    const show = (s) => (s.length > 60 ? `${s.slice(0, 57)}…` : s);
    ctx.warnAst('paren-redundant-ascription', node,
        `\`${show(before)}\` → \`${show(after)}\`: the ascribed value is already inside the ascription's parentheses`,
        1, null, null, { fix: { text: String(node) } });
}

/** is the repo-relative path a `Lemma/…` file? */
export function isLemmaPath(file) {
    return /(^|\/)Lemma\//.test(String(file ?? '').replace(/\\/g, '/'));
}

// ---------------------------------------------------------------------------------------------------------------
// `dot-notation`: `N.f x` → `x.f` when `x`'s declared type head is `N`.

/** binder body of a `(…)` / `{…}` / `[…]` group (a one-element wrapper is transparent) */
function binderInner(node) {
    const { LeanParenthesis, LeanBrace, LeanBracket, LeanArgsSpaceSeparated } = Lean.classes;
    let n = node;
    for (;;) {
        if (n instanceof LeanParenthesis || n instanceof LeanBrace || n instanceof LeanBracket) n = n.arg ?? n.args?.[0];
        else if (n instanceof LeanArgsSpaceSeparated && n.args.length === 1) n = n.args[0];
        else return n;
    }
}

// Quoting changes the spelling, not the name used for shadowing.
function scopedIdentifier(node) {
    const { LeanToken, LeanDoubleAngleQuotation } = Lean.classes;
    if (node instanceof LeanDoubleAngleQuotation) node = node.arg;
    return node instanceof LeanToken ? node.text : null;
}

/**
 * `(a b : T)` / `{d : ℕ}` / `(i : Fin n)` → `[{ name, type }]`; an unannotated binder
 * (`∑ t, …`, `fun t => …`) gives `type: null` — unknown types are never guessed.
 */
function typedBinders(node) {
    const { LeanColon, LeanArgsSpaceSeparated } = Lean.classes;
    const body = binderInner(node);
    if (body instanceof LeanColon) {
        const lhs = body.lhs instanceof LeanArgsSpaceSeparated ? body.lhs.args : [body.lhs];
        const names = lhs.map(scopedIdentifier);
        if (names.includes(null)) return [];
        return names.map(name => ({ name, type: body.rhs }));
    }
    const name = scopedIdentifier(body);
    return name == null ? [] : [{ name, type: null }];
}

/** identifier head of a type node: `Fin d` → `Fin`, `EuclideanSpace ℝ (Fin n)` → `EuclideanSpace` */
function typeHeadName(type) {
    const shape = unwrapParens(type);
    if (shape instanceof Lean.classes.LeanPow && finMatrixIndexType(shape)) return 'Matrix';
    const { LeanParenthesis, LeanArgsSpaceSeparated, LeanToken } = Lean.classes;
    let n = type;
    for (;;) {
        if (n instanceof LeanParenthesis) n = n.arg ?? n.args?.[0];
        else if (n instanceof LeanArgsSpaceSeparated) n = n.args[0];
        else break;
    }
    return n instanceof LeanToken ? n.text : null;
}

/**
 * A function type lives in the `Function` namespace: `u.Injective` resolves to
 * `Function.Injective u` for any `u` whose declared type is a plain arrow (`α → β`)
 * or a dependent `∀` (`∀ i, P i`). Returns `'Function'` for such a type node
 * (after peeling parens / space-separated applications), else `null`.
 * A bundled-hom arrow carries a subscript / modifier (`→*` MonoidHom, `→ₗ` LinearMap,
 * `→ₐ` AlgHom, `→+` AddMonoidHom) and is its own namespace, where `h.Injective` is not
 * valid Lean, so those stay silent. `⇒` (`fun`/`match`/`by`) is never a type.
 */
function functionTypeHead(type) {
    const { LeanParenthesis, LeanArgsSpaceSeparated, Lean_rightarrow, Lean_forall } = Lean.classes;
    let n = type;
    for (;;) {
        if (n instanceof LeanParenthesis) n = n.arg ?? n.args?.[0];
        else if (n instanceof LeanArgsSpaceSeparated) n = n.args[0];
        else break;
    }
    if (n instanceof Lean_rightarrow) return !n.subscript && !n.modifier ? 'Function' : null;
    if (n instanceof Lean_forall) return 'Function';
    return null;
}

/**
 * Element type of `(θ : Fin n → α)`. `θ[j]` has type `α`, so `α.f θ[j]` is `θ[j].f`
 * for any field. A bare `x : ℝ` does not use this: `Real.sqrt x` stays as written.
 * Unicode codomains match their ASCII namespace (`ℝ`/`Real`, `ℕ`/`Nat`, …).
 * A codomain that is itself a function type (`Fin n → (α → β)`) reports `Function`,
 * so `Function.Injective θ[j]` rewrites to `θ[j].Injective`.
 */
function finArrowElementHead(type) {
    const { LeanParenthesis, Lean_rightarrow } = Lean.classes;
    let n = type;
    while (n instanceof LeanParenthesis) n = n.arg ?? n.args?.[0];
    if (!(n instanceof Lean_rightarrow) || n.args?.length !== 2) return null;
    if (typeHeadName(n.args[0]) !== 'Fin') return null;
    return typeHeadName(n.args[1]) ?? functionTypeHead(n.args[1]);
}

/** Accept a Unicode alias when the receiver policy allows it. */
function dotTypeHeadMatches(typeHead, ns, allowAlias) {
    if (!typeHead) return false;
    if (typeHead === ns) return true;
    return !!allowAlias && ASCII_TYPE[ns] === typeHead;
}

/** statement / binder containers whose items run in source order */
const DOT_SEQUENCES = new Set(['LeanStatements', 'LeanArgsNewLineSeparated']);

const ROOT_MODULE = 'Instance.Algebra.Polynomial.Polyroots';
const ROOT_TYPES = new Map([['ℂ', 'Complex'], ['Complex', 'Complex'], ['ℝ', 'Real'], ['Real', 'Real']]);

// The repository's Real and Complex instances implement cubic roots with
// the power x ^ (3 : α)⁻¹. Require matching base and exponent types.
function preferCubeRoot(ctx, sink, node, scope) {
    const { LeanPow, LeanDiv, LeanColon, LeanToken, LeanParenthesis } = Lean.classes;
    const exponent = unwrapParens(node.rhs);
    if (!(exponent instanceof LeanColon)) return;
    const fraction = unwrapParens(exponent.lhs);
    if (!(fraction instanceof LeanDiv)) return;
    const numerator = unwrapParens(fraction.lhs);
    const denominator = unwrapParens(fraction.rhs);
    if (!(numerator instanceof LeanToken) || numerator.text !== '1' ||
        !(denominator instanceof LeanToken) || denominator.text !== '3') return;
    const typeName = (type) => {
        const name = unwrapParens(type);
        return name instanceof LeanToken ? name.text : null;
    };
    const exponentType = typeName(exponent.rhs);
    const kind = ROOT_TYPES.get(exponentType);
    if (!kind || scope.has(exponentType)) return;

    let base = unwrapParens(node.lhs);
    while (base instanceof LeanPow) {
        const power = unwrapParens(base.rhs);
        const literal = power instanceof LeanColon && ['ℕ', 'Nat'].includes(typeName(power.rhs))
            ? unwrapParens(power.lhs) : power;
        if (!(literal instanceof LeanToken) || !/^\d+$/.test(literal.text)) return;
        base = unwrapParens(base.lhs);
    }
    const baseType = base instanceof LeanColon ? base.rhs : base instanceof LeanToken ? scope.get(base.text) : null;
    const baseHead = typeName(baseType);
    if (ROOT_TYPES.get(baseHead) !== kind || scope.has(baseHead)) return;

    const operand = String(node.lhs).replace(/\s+/g, ' ').trim();
    const root = node.lhs instanceof LeanToken || node.lhs instanceof LeanParenthesis
        ? `∛${operand}` : `∛(${operand})`;
    const imported = ctx.scan.imports.some(({ module }) => module === ROOT_MODULE);
    const note = imported ? '' : ` (import ${ROOT_MODULE} if needed)`;
    sink.warnAst('prefer-cube-root', node, `write \`${root}\` for the ${kind} cube root${note}`, 1);
}

function preferImaginaryUnit(sink, node, scope) {
    const { LeanProperty, LeanToken } = Lean.classes;
    if (!(node instanceof LeanProperty) || !(node.lhs instanceof LeanToken) || node.lhs.text !== 'Complex' ||
        !(node.rhs instanceof LeanToken) || node.rhs.text !== 'I' || scope.has('Complex') || scope.has('I')) return;
    sink.warnAst('prefer-imaginary-unit', node,
        'write `I` where it resolves to `Complex.I` (use `open Complex (I)` if needed)', 1);
}

/** `Real.pi` → `π`. Skip a locally bound `Real` or `π` (Random measures use `π`). */
function preferPi(sink, node, scope) {
    const { LeanProperty, LeanToken } = Lean.classes;
    if (!(node instanceof LeanProperty) || !(node.lhs instanceof LeanToken) || node.lhs.text !== 'Real' ||
        !(node.rhs instanceof LeanToken) || node.rhs.text !== 'pi' || scope.has('Real') || scope.has('π')) return;
    sink.warnAst('prefer-pi', node, 'Real.pi should be simplified to π', 1);
}

/** `Real.sin _` → `_.sin`, and the same for `cos`. Lemma names stay as written. */
function preferSinCos(sink, node, scope) {
    const { LeanArgsSpaceSeparated, LeanProperty, LeanToken, LeanParenthesis } = Lean.classes;
    if (!(node instanceof LeanArgsSpaceSeparated) || node.args?.length !== 2 || scope.has('Real')) return;
    const [head, arg] = node.args;
    if (!(head instanceof LeanProperty) || !(head.lhs instanceof LeanToken) || head.lhs.text !== 'Real' ||
        !(head.rhs instanceof LeanToken) || (head.rhs.text !== 'sin' && head.rhs.text !== 'cos')) return;
    const field = head.rhs.text;
    const operand = String(arg ?? '').replace(/\s+/g, ' ').trim();
    if (!operand) return;
    const recv = arg instanceof LeanToken || arg instanceof LeanParenthesis ? operand : `(${operand})`;
    const shown = String(node).replace(/\s+/g, ' ').trim();
    sink.warnAst('prefer-sin-cos', node,
        `\`${shown}\` should be simplified to \`${recv}.${field}\``,
        1, null, shown, null, true);
}

/**
 * `Real.sqrt x` → `√x`: the repository's `√` is `Root.sqrt` (priority 1001) and the
 * `Root ℝ` instance is `Real.sqrt`, so at a call site the two agree. Only applications
 * are flagged — lemma names (`Real.sqrt_sq`, `simp [Real.sqrt]`) are left alone.
 */
const SQRT_MODULE = 'Instance.Algebra.Polynomial.Polyroots';

function preferSqrtNotation(ctx, sink, node, scope) {
    const { LeanProperty, LeanToken, LeanParenthesis } = Lean.classes;
    if (node.args?.length !== 2) return;
    const [head, arg] = node.args;
    if (!(head instanceof LeanProperty) || !(head.lhs instanceof LeanToken) || head.lhs.text !== 'Real' ||
        !(head.rhs instanceof LeanToken) || head.rhs.text !== 'sqrt' || scope.has('Real')) return;
    const operand = String(arg ?? '').replace(/\s+/g, ' ').trim();
    if (!operand) return;
    const root = arg instanceof LeanToken || arg instanceof LeanParenthesis ? `√${operand}` : `√(${operand})`;
    const imported = ctx.scan.imports.some(({ module }) => module === SQRT_MODULE);
    const note = imported ? '' : ` (import ${SQRT_MODULE} if needed)`;
    sink.warnAst('prefer-sqrt-notation', node, `write \`${root}\` for the real square root${note}`, 1);
}

/**
 * A `Nat.factorial x` argument is a `Fin` when either:
 * - the nearest enclosing `∑` / `∏` / stack binder for `x` is an unannotated
 *   `x < n` domain (the repository treats these index binders as `Fin`-shaped); or
 * - `x` is a bare identifier whose scoped explicit binder type has head `Fin`.
 * A nearer `Finset.range` (`x ∈ s`), quantifier `<` binder, or explicit `x : ℕ`
 * binder shadows a synthetic or outer Fin type.
 */
function finArgNameHead(arg, scope, node) {
    const {
        LeanBigOperator, LeanQuantifier, LeanToken, LeanColon, LeanArgsSpaceSeparated,
        LeanArgsCommaSeparated, Lean_lt,
    } = Lean.classes;
    if (!(arg instanceof LeanToken) || !arg.text || arg.text === '_') return null;
    const name = arg.text;

    for (let parent = node?.parent, child = node; parent; child = parent, parent = parent.parent) {
        if (!(parent instanceof LeanBigOperator) || child !== parent.scope) continue;
        let bound = parent.bound;
        while (bound instanceof LeanArgsSpaceSeparated && bound.args.length === 1) bound = bound.args[0];
        const binders = [];
        const collect = (n) => {
            if (!n || typeof n !== 'object') return;
            if (n instanceof LeanArgsCommaSeparated) {
                for (const a of n.args) collect(a);
                return;
            }
            if (n instanceof LeanColon) {
                const lhs = n.lhs instanceof LeanArgsSpaceSeparated ? n.lhs.args : [n.lhs];
                if (lhs.length && lhs.every((x) => x instanceof LeanToken)) {
                    for (const x of lhs) binders.push({ name: x.text, type: n.rhs });
                }
                return;
            }
            if (n instanceof Lean_lt) {
                if (n.lhs instanceof LeanToken) binders.push({ name: n.lhs.text, relation: true });
                return;
            }
            if (n instanceof LeanToken) binders.push({ name: n.text });
        };
        collect(bound);
        const hit = binders.findLast((b) => b.name === name);
        if (!hit) continue;
        if (hit.type) return typeHeadName(hit.type) === 'Fin' ? name : null;
        if (hit.relation) return parent instanceof LeanQuantifier ? null : name;
        return null;
    }

    const explicit = scope.get(name);
    return explicit != null && typeHeadName(explicit) === 'Fin' ? name : null;
}

/**
 * `Nat.factorial i` → `(i : ℕ).factorial` when `i` is a `Fin` index. A bare
 * `Nat` argument is left alone. Lemma names such as `Nat.factorial_succ` are not
 * applications and stay silent.
 */
function preferFactorialDot(sink, node, scope) {
    const { LeanArgsSpaceSeparated, LeanProperty, LeanToken } = Lean.classes;
    if (!(node instanceof LeanArgsSpaceSeparated) || node.args?.length !== 2 || scope.has('Nat')) return;
    const [head, arg] = node.args;
    if (!(head instanceof LeanProperty) || !(head.lhs instanceof LeanToken) || head.lhs.text !== 'Nat' ||
        !(head.rhs instanceof LeanToken) || head.rhs.text !== 'factorial') return;
    const name = finArgNameHead(arg, scope, node);
    if (!name) return;
    const operand = String(arg ?? '').replace(/\s+/g, ' ').trim();
    if (!operand) return;
    const shown = String(node).replace(/\s+/g, ' ').trim();
    const suggested = `(${operand} : ℕ).factorial`;
    sink.warnAst('prefer-factorial-dot', node,
        `\`${shown}\` should be simplified to: \`${suggested}\``,
        1, null, shown, null, true);
}

/**
 * `Function.sum f` → `f.sum` and `Function.max f` → `f.max`: generalized field notation for
 * `Function` helpers. The receiver keeps the parentheses it was written with, so
 * `Function.sum (Matrix.transpose (G + x' t).exp)` becomes
 * `(Matrix.transpose (G + x' t).exp).sum`, and `Function.max (G + x'[t])ᵀ` becomes
 * `(G + x'[t])ᵀ.max`. An unparenthesized lambda receives the pair that postfix field notation needs:
 * `Function.max fun b => …` → `(fun b => …).max`.
 *
 * A parenthesized application in head position also moves its extra arguments out:
 * `(Function.sum f) a` → `f.sum a`; the unparenthesized `Function.sum f a` is the same term
 * (application is left-associative) and rewrites the same way. A bare `Function.<field>` reference
 * (`rw [Function.sum]`, `rw [Function.max, …]`, `simp [Function.sum]`) has no argument and is never
 * flagged, as are `@Function.<field> …` and a locally bound `Function`. A `_` receiver is skipped:
 * the hole carries no type for the field lookup.
 *
 * The replacement is emitted as `fix.mode: 'replace'`, but it has no local parse proof;
 * `applyLintFixes` therefore leaves it as a warning unless the caller names this rule explicitly.
 */
function preferFunctionFieldDot(sink, node, scope, field, rule) {
    const { LeanArgsSpaceSeparated, LeanFun, LeanParenthesis, LeanProperty, LeanToken } = Lean.classes;
    if (!(node instanceof LeanArgsSpaceSeparated) || (node.args?.length ?? 0) < 2) return;
    if (scope.has('Function')) return;
    // `(Function.field f) a` is reported once, on the enclosing application, which also
    // moves the extra arguments out of the parentheses.
    if (node.parent instanceof LeanParenthesis && node.parent.arg === node &&
        node.parent.parent instanceof LeanArgsSpaceSeparated && node.parent.parent.args?.[0] === node.parent) return;
    const isTarget = (h) => h instanceof LeanProperty && h.lhs instanceof LeanToken && h.lhs.text === 'Function' &&
        h.rhs instanceof LeanToken && h.rhs.text === field;
    let args = node.args;
    let outer = [];
    if (!isTarget(args[0])) {
        // `(Function.field f) a`: the parenthesized application is the head of this one
        const inner = args[0] instanceof LeanParenthesis ? args[0].arg : null;
        if (!(inner instanceof LeanArgsSpaceSeparated) || !isTarget(inner.args?.[0])) return;
        args = inner.args;
        outer = node.args.slice(1);
    }
    const recv = args[1];
    if (!recv) return;
    const recvText = String(recv).replace(/\s+/g, ' ').trim();
    if (!recvText || recvText === '_') return;
    const dottedReceiver = recv instanceof LeanFun ? `(${recvText})` : recvText;
    const extra = [...args.slice(2), ...outer].map((a) => String(a).replace(/\s+/g, ' ').trim());
    const shown = String(node).replace(/\s+/g, ' ').trim();
    const rewritten = [`${dottedReceiver}.${field}`, ...extra].join(' ');
    sink.warnAst(rule, node, `\`${shown}\` should be simplified to \`${rewritten}\``,
        1, null, shown, { fix: { text: shown, with: rewritten, mode: 'replace' } });
}

function preferSumDot(sink, node, scope) {
    preferFunctionFieldDot(sink, node, scope, 'sum', 'prefer-sum-dot');
}

function preferMaxDot(sink, node, scope) {
    preferFunctionFieldDot(sink, node, scope, 'max', 'prefer-max-dot');
}

/**
 * `Matrix.transpose f` → `fᵀ`: `ᵀ` is the postfix spelling of the same function (Mathlib's
 * `postfix:1024 "ᵀ"` in `scoped[Matrix]`; the repository re-declares it in `Notation/Transpose.lean`).
 * `matrix-transpose` already reports `A.transpose` when it can track `A`'s matrix type; this branch
 * catches the applied form, whose receiver is a compound term with no tracked type
 * (`Matrix.transpose (G + x' t).exp`).
 *
 * The pair the source wrote around the application only groups it, so it goes away with the
 * rewrite: `(Matrix.transpose X).sum.log` → `Xᵀ.sum.log`. `ᵀ` binds tighter than application and
 * field notation, so the result reads exactly as before. A receiver with a top-level space keeps
 * its own pair (`Matrix.transpose (f x)` → `(f x)ᵀ`), since `ᵀ` would otherwise attach to the last atom.
 * Fixable, but **not by default**: a notation substitution has no local parse proof (see "Fix safety"
 * in `lint/README.md`), so `--fix` reports it as skipped and the rewrite happens only when the rule is
 * named explicitly (`applyLintFixes(source, { rules: ['matrix-transpose'] })`). Not an AGENTS.md rule
 * beyond the existing `matrix-transpose` convention quote.
 */
function preferTransposeNotation(sink, node, scope) {
    const { LeanArgsSpaceSeparated, LeanParenthesis, LeanProperty, LeanToken } = Lean.classes;
    if (!(node instanceof LeanArgsSpaceSeparated) || (node.args?.length ?? 0) < 2) return;
    if (scope.has('Matrix')) return;
    const [head, recv, ...rest] = node.args;
    if (!(head instanceof LeanProperty) || !(head.lhs instanceof LeanToken) || head.lhs.text !== 'Matrix' ||
        !(head.rhs instanceof LeanToken) || head.rhs.text !== 'transpose') return;
    const recvText = String(recv ?? '').replace(/\s+/g, ' ').trim();
    if (!recvText || recvText === '_') return;
    const operand = hasTopLevelSpace(recvText) ? `(${recvText})ᵀ` : `${recvText}ᵀ`;
    const postfixed = [operand, ...rest.map((a) => String(a).replace(/\s+/g, ' ').trim())].join(' ');
    // a grouping pair around the whole application; not the notation's own delimiter (`𝔼[…]`, `ℙ[…]`)
    const paren = node.parent instanceof LeanParenthesis && (node.parent.arg ?? node.parent.args?.[0]) === node &&
        !isRandomNotationBodyParen(node.parent) ? node.parent : null;
    const shown = paren ? `(${String(node).replace(/\s+/g, ' ').trim()})` : String(node).replace(/\s+/g, ' ').trim();
    sink.warnAst('matrix-transpose', node,
        `\`${shown}\` can be written \`${postfixed}\` (requires \`open scoped Matrix\`)`,
        1, null, shown, { fix: { text: shown, with: postfixed, mode: 'replace' } });
}

/**
 * The two operand types of `A ⊕ B` → `[A, B]`. The grammar nests `A ⊕ B ≃ C` as
 * `A ⊕ (B ≃ C)` (the `≃` lands in the `⊕` right operand), so that shape is normalized
 * back to `A ⊕ B` — the `toFun` of the enclosing equivalence then has scrutinee `A ⊕ B`.
 */
function sumOperands(type) {
    const { LeanParenthesis, Lean_oplus, Lean_simeq } = Lean.classes;
    let n = type;
    while (n instanceof LeanParenthesis) n = n.arg ?? n.args?.[0];
    if (!(n instanceof Lean_oplus) || n.args?.length !== 2) return null;
    const [left, right] = n.args;
    return [left, right instanceof Lean_simeq ? right.args?.[0] : right];
}

/**
 * `fun | Sum.inl t => … | Sum.inr t => …` over a scrutinee `A ⊕ B`: bind `t` to `A`
 * (left) or `B` (right). Names bound to different heads in the two alternatives stay unknown.
 */
function sumPatternBindings(value, type) {
    const parts = sumOperands(type);
    if (!parts) return null;
    const { LeanArgsSpaceSeparated, LeanProperty, LeanToken } = Lean.classes;
    const bound = new Map();
    const conflicting = new Set();
    const scan = (n) => {
        if (!n || typeof n !== 'object') return;
        if (n instanceof LeanArgsSpaceSeparated && n.args?.length === 2) {
            const [head, arg] = n.args;
            if (head instanceof LeanProperty && head.lhs instanceof LeanToken && head.lhs.text === 'Sum' &&
                head.rhs instanceof LeanToken && (head.rhs.text === 'inl' || head.rhs.text === 'inr') &&
                arg instanceof LeanToken && arg.text) {
                const component = head.rhs.text === 'inl' ? parts[0] : parts[1];
                if (!bound.has(arg.text)) bound.set(arg.text, component);
                else if (typeHeadName(bound.get(arg.text)) !== typeHeadName(component)) conflicting.add(arg.text);
            }
        }
        for (const a of n.args || []) scan(a);
    };
    scan(value);
    for (const name of conflicting) bound.delete(name);
    return bound;
}

/**
 * Generalized field notation: `Ns.f obj` → `obj.f` (`Fin.ropeEven t` → `t.ropeEven`), and for 3+
 * explicit args `Ns.f a1 … ak obj` → `obj.f a1 … ak` (`Fin.castAdd d t` → `t.castAdd d`) when `obj`
 * is the FIRST explicit argument whose declared type head is `Ns`, every earlier explicit arg is a
 * bare identifier that does not share `Ns` as its type head (the receiver slot must be unambiguous —
 * `Fin.h t u` with two `Fin` args is skipped), and later arguments pass through unchanged so they may
 * be non-bare (`Function.SEq a (b ++ c)` → `a.SEq (b ++ c)`).
 * A 2-arg receiver may also be a GetElem (`α.f θ[j]` → `θ[j].f`) when the base is a binder
 * `(θ : Fin n → α)`. The codomain may be the Unicode type of `Ns` (`ℝ` for `Real`).
 * A receiver whose declared type is itself an arrow or `∀` (`u : α → β`, `f : ∀ i, P i`) is treated
 * as a `Function` namespace member, so `Function.Injective u` → `u.Injective` for any `Function.*`
 * field (the GetElem codomain case extends this: `Function.Injective θ[j]` → `θ[j].Injective`).
 *
 * A scoped environment of local binders → type node is kept in source order (declaration binders,
 * `∑` / `∏` / `∀` / `∃` binder lists, `fun` parameters, typed `let` / `have`); the nearest binding
 * wins (shadowing). Unannotated binders stay unknown, so a pattern binder never warns. Only the
 * declared type *head* is compared (no elaboration); `simp [Fin.ropeEven]` has no argument and is
 * therefore never flagged. Not an AGENTS.md rule (user request).
 */
function scopedNotation(ctx, sink, decl, { dot, cube, imaginary, pi, sincos, sumDot, maxDot, sqrt, factorialDot, heq, finProof, natApp, transpose, mulvec, product, matrixOf, vecCons }) {
    if (/\.echo\.lean$/.test(String(ctx.file ?? ''))) return; // generated by render.js --echo
    const {
        LeanAssign, LeanColon, LeanArgsSpaceSeparated, LeanProperty, LeanToken, LeanGet,
        LeanBigOperator, Lean_forall, Lean_exists, LeanFun, LeanLet, LeanHave, LeanRightarrow, LeanTactic,
    } = Lean.classes;
    const env = new Map();

    const checkMatrixOf = (node, scope) => {
        const [head, fn] = node.args;
        if (node.args.length !== 2 || !(head instanceof LeanProperty) ||
            head.lhs.text !== 'Matrix' || head.rhs.text !== 'of' ||
            scope.has('Matrix') || scope.has('Fin')) return;
        const rows = unwrapParens(fn);
        if (vecCons) {
            const opensMatrixVecCons = () => {
                if (scope.has('vecCons')) return false;
                const scan = ctx.scan ?? {};
                if (scan.namespaces?.has('Matrix')) return true;
                for (const e of scan.openEntries ?? []) {
                    if (e.name !== 'Matrix') continue;
                    const code = String(e.code ?? '')
                        .replace(/^\s*(?:public|private)\s+/, '')
                        .replace(/^open\s+/, '')
                        .replace(/^(?:scoped|local)\s+/, '')
                        .replace(/\s*\bin\s+.*$/, '')
                        .trim();
                    const tail = new RegExp(`^Matrix\\s+([^\\n]*)`).exec(code)?.[1]?.trim() ?? '';
                    if (!tail) return true;
                    if (/^hiding\b/.test(tail)) {
                        if (/(^|[\s,(])vecCons(?=$|[\s,)])/.test(tail)) continue;
                        return true;
                    }
                    if (/^renaming\b/.test(tail)) {
                        if (/(^|[\s,])\S+\s*→\s*vecCons(?=$|[\s,])/.test(tail)) return true;
                        if (/(^|[\s,])vecCons\s*→/.test(tail)) continue;
                        return true;
                    }
                    if (e.selective || tail.startsWith('(')) {
                        return /(^|[\s,(])vecCons(?=$|[\s,)])/.test(tail);
                    }
                    return true;
                }
                return false;
            };
            const unwrapArg = (expr) => {
                const { LeanArgsIndented, LeanArgsNewLineSeparated } = Lean.classes;
                let n = unwrapParens(expr);
                while ((n instanceof LeanArgsNewLineSeparated || n instanceof LeanArgsIndented) && n.args?.length === 1) {
                    n = unwrapParens(n.args[0]);
                }
                return n;
            };
            const flattenCons = (expr) => {
                const app = unwrapArg(expr);
                if (!app?.args) return null;
                if (app.args.length === 3) return { node: app, args: app.args };
                if (app.args.length === 2) {
                    const [first, second] = app.args;
                    if (first?.args?.length === 2) return { node: app, args: [...first.args, second] };
                    const tail = unwrapArg(second);
                    if ((first instanceof LeanToken || first instanceof LeanProperty) && tail?.args?.length === 2) {
                        return { node: app, args: [first, ...tail.args] };
                    }
                }
                return null;
            };
            const isMatrixVecCons = (head) => {
                if (head instanceof LeanProperty) {
                    return head.lhs.text === 'Matrix' && head.rhs.text === 'vecCons';
                }
                return head instanceof LeanToken && head.text === 'vecCons' && opensMatrixVecCons();
            };
            let consExpr = rows;
            while (consExpr) {
                const consApp = flattenCons(consExpr);
                if (consApp?.args.length !== 3 || !isMatrixVecCons(consApp.args[0])) break;
                const cons = consApp.args[0];
                const shown = String(cons).replace(/\s+/g, ' ').trim();
                sink.warnAst('matrix-veccons-vstack', cons,
                    'prefer `Matrix.vstack (row : Fin 1 → Fin p → α) rows` for prepending a row with p columns. ' +
                    'If the result needs n + 1 rows, cast the row dimension from 1 + n using `Nat.add_comm 1 n`',
                    1, null, shown, null, true);
                consExpr = consApp.args[2];
            }
        }
        if (!matrixOf || !(fn instanceof LeanFun)) return;
        const arrow = fn.arg;
        if (!(arrow instanceof LeanRightarrow)) return;
        const finDim = type => type instanceof LeanArgsSpaceSeparated && type.args.length === 2 &&
            type.args[0].text === 'Fin' ? type.args[1] : null;
        const lhs = arrow.lhs;
        let i, j, m, n;
        if (lhs instanceof LeanColon && lhs.lhs instanceof LeanArgsSpaceSeparated && lhs.lhs.args.length === 2) {
            [i, j] = lhs.lhs.args;
            m = n = finDim(lhs.rhs);
        } else if (lhs instanceof LeanArgsSpaceSeparated && lhs.args.length === 2) {
            const [row, col] = lhs.args.map(b => b instanceof Lean.classes.LeanParenthesis ? b.args[0] : null);
            if (!(row instanceof LeanColon && col instanceof LeanColon)) return;
            i = row.lhs;
            j = col.lhs;
            m = finDim(row.rhs);
            n = finDim(col.rhs);
        } else return;
        if (!(i instanceof LeanToken && j instanceof LeanToken) || !m || !n) return;
        // Avoid capture in grouped binders and dependent column dimensions.
        if (i.text !== '_' && [...n.traverse()].some(t => t instanceof LeanToken && t.text === i.text)) return;
        const header = `Matrix.of fun ${arrow.lhs} ${arrow.operator}`;
        sink.warnAst('matrix-of-stack', node,
            `replace \`${header}\` with \`[${i} < ${m}] [${j} < ${n}]\` and keep the body unchanged`,
            1, null, header, null, true);
    };

    // Indexing a concatenation is safe when both sides have real elements.
    const realElementType = (expr, scope) => {
        const base = unwrapParens(expr);
        if (base instanceof LeanToken) {
            const type = unwrapParens(scope.get(base.text));
            if (dotTypeHeadMatches(finArrowElementHead(type), 'Real', true)) return type.rhs;
        } else if (base instanceof Lean.classes.LeanAppend) {
            return realElementType(base.lhs, scope) && realElementType(base.rhs, scope);
        } else if (base instanceof Lean.classes.LeanVecNotation && base.args.length === 1) {
            return realType(base.args[0], scope);
        }
        return null;
    };

    // Return the existing type node only when the expression itself is real.
    // Real.exp and Real.log also accept inputs coerced from other types.
    const realType = (expr, scope) => {
        const term = unwrapParens(expr);
        if (!term) return null;
        const real = type => dotTypeHeadMatches(typeHeadName(type), 'Real', true) ? type : null;
        if (term instanceof LeanToken) return real(scope.get(term.text));
        if (term instanceof LeanArgsSpaceSeparated) {
            const [fn, ...args] = term.args;
            if (!(fn instanceof LeanToken)) return null;
            let type = scope.get(fn.text);
            const params = localFunctionParams(type);
            if (params) return args.length === params.length && !params.some(p => mentions(type.rhs, p.name))
                ? real(type.rhs) : null;
            for (const arg of args) {
                const arrow = unwrapParens(type);
                if (!(arrow instanceof Lean.classes.Lean_rightarrow) || arrow.subscript || arrow.modifier ||
                    unwrapParens(arrow.lhs) instanceof LeanColon || unwrapParens(arg) instanceof LeanAssign) return null;
                type = arrow.rhs;
            }
            return real(type);
        }
        if (term instanceof LeanColon) return real(term.rhs);
        if (term instanceof LeanGet && !(term.rhs instanceof LeanColon)) return realElementType(term.lhs, scope);
        if (term instanceof Lean.classes.LeanNeg) return realType(term.arg, scope);
        if (['LeanAdd', 'LeanSub', 'LeanMul', 'LeanDiv', 'Lean_sqcup', 'Lean_sqcap'].includes(term.constructor.name)
            && !term.subscript) {
            return realType(term.lhs, scope) && realType(term.rhs, scope);
        }
        return null;
    };

    // Track the matrix head only. The shape may change under transpose.
    const matrixType = (expr, scope) => {
        const t = unwrapParens(expr);
        if (t instanceof Lean.classes.LeanInv || t instanceof Lean.classes.LeanTranspose)
            return matrixType(t.arg, scope);
        if (t instanceof LeanProperty && t.rhs.text === 'transpose') return matrixType(t.lhs, scope);
        if (t instanceof Lean.classes.LeanAdd || t instanceof Lean.classes.LeanSub)
            return matrixType(t.lhs, scope) && matrixType(t.rhs, scope);
        const type = t instanceof LeanToken ? scope.get(t.text) : t instanceof LeanColon ? t.rhs : null;
        return typeHeadName(type) === 'Matrix' ? type : null;
    };
    const matrixWarning = (rule, node, replacement) => {
        const shown = String(node).replace(/\s+/g, ' ').trim();
        const hint = rule === 'dot-product' ? '' : ' (requires `open scoped Matrix`)';
        sink.warnAst(rule, node, `\`${shown}\` can be written \`${replacement}\`${hint}`, 1, null, shown, null, true);
    };
    const checkProduct = (node, scope) => {
        const [head, arg, last] = node.args;
        let replacement, rule;
        if (product && node.args.length === 3 && head instanceof LeanToken &&
            head.text === 'dotProduct' && !scope.has('dotProduct')) {
            rule = 'dot-product';
            replacement = `${arg} ⬝ᵥ ${last}`;
        } else if (mulvec && node.args.length === 2 && head instanceof LeanProperty &&
            head.rhs.text === 'mulVec' && matrixType(head.lhs, scope)) {
            rule = 'matrix-mulvec';
            replacement = `${head.lhs} *ᵥ ${arg}`;
        } else return;
        if (node.args.some(a => unwrapParens(a) instanceof LeanAssign)) return;
        // Both products bind more tightly than addition and multiplication.
        const L = Lean.classes;
        const loose = [L.LeanParenthesis, L.LeanAssign, L.LeanEq, L.LeanAdd, L.LeanSub, L.LeanMul]
            .some(C => node.parent instanceof C);
        matrixWarning(rule, node, loose ? replacement : `(${replacement})`);
    };

    const checkApplication = (node, scope) => {
        const args = node.args;
        if (!args || args.length < 2) return;
        const head = args[0];
        // two-component dotted constant `Ns.f` applied to one or more explicit arguments
        if (!(head instanceof LeanProperty) || !(head.lhs instanceof LeanToken) || !(head.rhs instanceof LeanToken)) return;
        const ns = head.lhs.text;
        const field = head.rhs.text;
        if (!ns || !field || scope.has(ns)) return;
        // `Function.sum f` / `Function.max f` have dedicated rules with their own fixers
        if (ns === 'Function' && (field === 'sum' || field === 'max')) return;
        if (ns === 'Real' && (field === 'exp' || field === 'log')) {
            if (args.length !== 2 || !realType(args[1], scope)) return;
            const shown = String(node).replace(/\s+/g, ' ').trim();
            const operand = String(args[1]).replace(/\s+/g, ' ').trim();
            const recv = args[1] instanceof LeanToken || args[1] instanceof Lean.classes.LeanParenthesis ||
                args[1] instanceof LeanGet ? operand : `(${operand})`;
            sink.warnAst('dot-notation', node, `\`${shown}\` can be written \`${recv}.${field}\``, 1, null, shown, null, true);
            return;
        }

        const bareToken = (a) => a instanceof LeanToken && a.text && a.text !== '_';

        const ascribedType = (arg) => {
            if (!(arg instanceof Lean.classes.LeanParenthesis)) return null;
            const term = unwrapParens(arg);
            return term instanceof LeanColon ? term.rhs : null;
        };
        // Comparisons need the expected Bool type to insert the Prop coercion
        // before field lookup. Keep any existing ascription on the operand.
        if (ns === 'Bool' && field === 'toNat') {
            if (args.length !== 2) return;
            const arg = args[1];
            const term = unwrapParens(arg);
            if (!term || term instanceof LeanAssign || term.text === '_') return;
            const annotated = ascribedType(arg);
            const operand = String(annotated ? arg : term).replace(/\s+/g, ' ').trim();
            const recv = typeHeadName(annotated) === 'Bool' ? operand : `(${operand} : Bool)`;
            const shown = String(node).replace(/\s+/g, ' ').trim();
            sink.warnAst('dot-notation', node, `\`${shown}\` can be written \`${recv}.toNat\``, 1, null, shown, null, true);
            return;
        }
        // A plain ascription can leave the original function type visible to
        // field lookup. The shape macro instead emits "show ... from ...".
        const annotationHead = (arg, type) => {
            const annotated = typeHeadName(type);
            const value = unwrapParens(unwrapParens(arg).lhs);
            if (bareToken(value) && !(type instanceof Lean.classes.LeanPow)) {
                const original = scope.get(value.text);
                const originalHead = typeHeadName(original) ?? functionTypeHead(original);
                if (originalHead && !dotTypeHeadMatches(originalHead, ns, true)) return null;
            }
            return annotated;
        };
        // Keep the entire ascription as the receiver, including its parentheses.
        // A slice `θ[:j]` is not the arrow codomain, so it is not a receiver.
        const receiver = (arg) => {
            const type = ascribedType(arg);
            if (type) return { type, arg, spelling: String(arg) };
            if (bareToken(arg)) return { name: arg.text, indexed: false, spelling: arg.text };
            if (!(arg instanceof LeanGet)) return null;
            const base = arg.lhs ?? arg.args?.[0];
            const index = arg.rhs ?? arg.args?.[1];
            if (!bareToken(base) || index instanceof LeanColon) return null;
            return { name: base.text, indexed: true, spelling: String(arg).replace(/\s+/g, ' ').trim() };
        };
        const receiverHead = (recv) => {
            if (recv.type) return annotationHead(recv.arg, recv.type);
            const type = scope.get(recv.name);
            if (type == null) return null;
            if (!recv.indexed) return typeHeadName(type) ?? functionTypeHead(type);
            return finArrowElementHead(type);
        };

        // Int.gcd_pos_of_ne_zero_left {a : ℤ} (b : ℤ) (ha : a ≠ 0)
        // uses the implicit a. Never fall through to selecting b, even on
        // partial applications or when the proof does not reveal a.
        if (ns === 'Int' && field === 'gcd_pos_of_ne_zero_left') {
            if (args.length !== 3 || scope.has('NeZero')) return;
            const proof = unwrapParens(args[2]);
            if (!(proof instanceof LeanArgsSpaceSeparated) || proof.args.length !== 2) return;
            const [lemma, value] = proof.args;
            if (!(lemma instanceof LeanProperty) || lemma.lhs?.text !== 'NeZero' ||
                lemma.rhs?.text !== 'ne' || !bareToken(value)) return;
            if (!dotTypeHeadMatches(typeHeadName(scope.get(value.text)), ns, true)) return;
            const shown = String(node).replace(/\s+/g, ' ').trim();
            const rewritten = [`${value.text}.${field}`, ...args.slice(1)].join(' ').replace(/\s+/g, ' ').trim();
            sink.warnAst('dot-notation', node, `\`${shown}\` can be written \`${rewritten}\``, 1, null, shown, null, true);
            return;
        }

        // Known first receivers take precedence over guessing from argument types.
        // Both arguments of Int.gcd can be integers.
        const firstReceiver = (ns === 'Int' && field === 'gcd') || (ns === 'Complex' && field === 'arg');
        if (args.length === 2 || firstReceiver) {
            const recv = receiver(args[1]);
            if (!recv) return;
            const head = receiverHead(recv);
            if (!dotTypeHeadMatches(head, ns, recv.indexed || firstReceiver)) return;
            const shown = String(node).replace(/\s+/g, ' ').trim();
            const rewritten = [`${recv.spelling}.${field}`, ...args.slice(2)].join(' ').replace(/\s+/g, ' ').trim();
            sink.warnAst('dot-notation', node, `\`${shown}\` can be written \`${rewritten}\``, 1, null, shown, null, true);
            return;
        }

        // For other calls, estimate the receiver from the visible arguments.
        // `Function.SEq a (b ++ c)` → `a.SEq (b ++ c)`; `Fin.castAdd d t` → `t.castAdd d`.
        // Keep the ambiguity guard: exactly one `Ns`-typed argument may match (so `Fin.h t u`
        // and `Function.comp f g` stay silent), and every earlier argument must be a bare, known
        // non-`Ns` argument. Later arguments pass through unchanged, so they may be non-bare (`b ++ c`).
        const rest = args.slice(1);
        // Match Unicode and ASCII types together so {p : ℕ} can supply a later
        // Nat receiver, and (n : Nat) (p : ℕ) is still ambiguous.
        let r = -1;
        for (let i = 0; i < rest.length; i++) {
            // Named arguments stay in the output but occupy no positional slot.
            // A named receiver already supplied by the caller is ambiguous.
            const named = rest[i] instanceof Lean.classes.LeanParenthesis && rest[i].arg;
            if (named instanceof LeanAssign && bareToken(named.lhs)) {
                const value = receiver(named.rhs);
                if (value && dotTypeHeadMatches(receiverHead(value), ns, true)) return;
                continue;
            }
            const annotation = ascribedType(rest[i]);
            const type = annotation ?? (bareToken(rest[i]) ? scope.get(rest[i].text) : null);
            if (type == null) {
                if (r < 0) return;
                continue;
            }
            const typeHead = annotation ? annotationHead(rest[i], annotation) : typeHeadName(type) ?? functionTypeHead(type);
            if (annotation && !typeHead) return;
            if (!dotTypeHeadMatches(typeHead, ns, true)) continue;
            if (r >= 0) return;
            r = i;
        }
        if (r < 0) return;
        const others = rest.filter((_, i) => i !== r).map((a) => String(a).replace(/\s+/g, ' ').trim());
        const shown = String(node).replace(/\s+/g, ' ').trim();
        const rewritten = `${rest[r]}.${field}${others.length ? ` ${others.join(' ')}` : ''}`;
        sink.warnAst('dot-notation', node, `\`${shown}\` can be written \`${rewritten}\``, 1, null, shown, null, true);
    };

    /** bindings a statement introduces for the statements after it (`let t : Fin d := …`) */
    const introducedBinders = (item, scope) => {
        if (item instanceof LeanTactic && item.tacticName === 'intro') return item.args.flatMap(typedBinders);
        if (!(item instanceof LeanLet) && !(item instanceof LeanHave)) return [];
        const head = item.args?.[0];
        if (item instanceof LeanLet && head instanceof LeanAssign && localFunctionParams(head.lhs))
            return [{ name: head.lhs.lhs.args[0].text, type: head.lhs }];
        if ((dot || transpose || mulvec) && item instanceof LeanLet && head instanceof LeanAssign && head.lhs instanceof LeanToken)
            return [{ name: head.lhs.text, type: realType(head.rhs, scope) ??
                ((transpose || mulvec) ? matrixType(head.rhs, scope) : null) }];
        return typedBinders(head instanceof LeanAssign ? head.lhs : head);
    };

    const walkSequence = (node, scope) => {
        const saved = [];
        for (const item of node.args || []) {
            walkTerm(item, scope);
            for (const b of introducedBinders(item, scope)) {
                saved.push([b.name, scope.has(b.name), scope.get(b.name)]);
                scope.set(b.name, b.type);
            }
        }
        for (let i = saved.length - 1; i >= 0; i--) {
            const [name, had, value] = saved[i];
            if (had) scope.set(name, value);
            else scope.delete(name);
        }
    };

    const walkTerm = (node, scope) => {
        if (!node || typeof node !== 'object') return;
        if (finProof && node instanceof LeanGet) finGetElemProof(ctx, sink, node, scope);
        if (transpose && node instanceof LeanProperty && node.rhs.text === 'transpose' && matrixType(node.lhs, scope))
            matrixWarning('matrix-transpose', node, `${node.lhs}ᵀ`);
        if (cube && node instanceof Lean.classes.LeanPow) preferCubeRoot(ctx, sink, node, scope);
        if (imaginary && node instanceof LeanProperty) preferImaginaryUnit(sink, node, scope);
        if (pi && node instanceof LeanProperty) preferPi(sink, node, scope);
        if (node instanceof LeanArgsSpaceSeparated) {
            if (natApp) natGetElemApp(sink, node, scope);
            if (sincos) preferSinCos(sink, node, scope);
            if (sumDot) preferSumDot(sink, node, scope);
            if (maxDot) preferMaxDot(sink, node, scope);
            if (transpose) preferTransposeNotation(sink, node, scope);
            if (factorialDot) preferFactorialDot(sink, node, scope);
            if (sqrt) preferSqrtNotation(ctx, sink, node, scope);
            if (heq && node.args.length === 3) {
                const [head, lhs, rhs] = node.args;
                if (head instanceof LeanToken && head.text === 'HEq' && !scope.has('HEq')) {
                    const infix = `${String(lhs).trim()} ≍ ${String(rhs).trim()}`;
                    sink.warnAst('prefer-infix-heq', node,
                        `write \`${infix}\` for heterogeneous equality (parenthesize where needed)`, 1);
                }
            }
            if (dot) checkApplication(node, scope);
            if (matrixOf || vecCons) checkMatrixOf(node, scope);
            if (mulvec || product) checkProduct(node, scope);
            for (const a of node.args || []) walkTerm(a, scope);
            return;
        }
        if (DOT_SEQUENCES.has(node.constructor?.name)) {
            walkSequence(node, scope);
            return;
        }
        // `let e : A ⊕ B ≃ C := { toFun := fun | Sum.inl t => … }`: pattern binders
        if (node instanceof LeanLet || node instanceof LeanHave) {
            const head = node.args?.[0];
            if (head instanceof LeanAssign && head.lhs instanceof LeanColon) {
                const params = localFunctionParams(head.lhs);
                if (params) {
                    const inner = new Map(scope);
                    for (const b of params) {
                        walkTerm(b.type, inner);
                        inner.set(b.name, b.type);
                    }
                    walkTerm(head.lhs.rhs, inner);
                    walkTerm(head.rhs, inner);
                    return;
                }
                const patterns = sumPatternBindings(head.rhs, head.lhs.rhs);
                if (patterns?.size) {
                    walkTerm(head.lhs, scope);
                    const inner = new Map(scope);
                    for (const [name, type] of patterns) inner.set(name, type);
                    walkTerm(head.rhs, inner);
                    return;
                }
            }
        }
        if (node instanceof LeanBigOperator || node instanceof Lean_forall || node instanceof Lean_exists) {
            const binder = node.args?.[0];
            const body = node.args?.[1];
            if (binder != null && body != null) {
                const inner = new Map(scope);
                const params = binder instanceof LeanArgsSpaceSeparated &&
                    (node instanceof Lean_forall || node instanceof Lean_exists) ? binder.args : [binder];
                for (const param of params) {
                    const bindings = typedBinders(param);
                    if (!bindings.length) walkTerm(param, inner);
                    else if (bindings[0].type) walkTerm(bindings[0].type, inner);
                    for (const b of bindings) inner.set(b.name, b.type);
                }
                walkTerm(body, inner);
                return;
            }
        }
        if (node instanceof LeanFun) {
            const arrow = node.arg ?? node.args?.[0];
            if (arrow instanceof LeanRightarrow) {
                walkTerm(arrow.lhs, scope);
                const inner = new Map(scope);
                const params = arrow.lhs instanceof LeanArgsSpaceSeparated ? arrow.lhs.args : [arrow.lhs];
                for (const b of params.flatMap(typedBinders)) inner.set(b.name, b.type);
                walkTerm(arrow.rhs, inner);
                return;
            }
        }
        for (const a of node.args || []) walkTerm(a, scope);
    };

    // declaration binders, in order; a binder's type is checked with the binders before it
    const seedSignature = (node) => {
        if (!node || typeof node !== 'object') return;
        if (node instanceof LeanToken) return; // the declaration's own name
        const binders = typedBinders(node);
        if (binders.length) {
            for (const b of binders) if (b.type) walkTerm(b.type, env);
            for (const b of binders) env.set(b.name, b.type);
            return;
        }
        for (const a of node.args || []) seedSignature(a);
    };

    const assign = decl.assignment ?? decl.args?.find((a) => a instanceof LeanAssign);
    const colon = assign instanceof LeanAssign ? assign.lhs : null;
    if (colon instanceof LeanColon) {
        if (colon.lhs) seedSignature(colon.lhs);
        if (colon.rhs) walkTerm(colon.rhs, env);
    }
    if (assign?.rhs) walkTerm(assign.rhs, env);
}

/**
 * `decl-keyword-dir`: a `theorem` in a `Lemma/` file (AGENTS.md: `Lemma/` holds only `lemma`s). The keyword is the
 * node class (`LeanTheorem`), so modifiers (`private`, `noncomputable`, `@[…]`), comments, strings and names like
 * `theorem_foo` never match. Quotes the declaration head (the reprint's line holding the keyword).
 */
function declKeywordDir(ctx, decl) {
    const { LeanTheorem } = Lean.classes;
    if (!(decl instanceof LeanTheorem)) return;
    // the reprint without the `@[…]` prefix (a mis-parsed attribute can swallow the previous declaration)
    let text = String(decl).replace(/^\n+/, '');
    const attr = decl.attribute != null ? String(decl.attribute) : '';
    if (attr && text.startsWith(attr)) text = text.slice(attr.length);
    const lines = text.replace(/^\s+/, '').split('\n');
    const head = (lines.find((l) => /(^|\s)theorem\b/.test(l)) ?? lines[0]).trim();
    const name = declName(decl) ?? /(?:^|\s)theorem\s+([^\s:({[⦃]+)/.exec(head)?.[1];
    const stmt = head.length > 120 ? `${head.slice(0, 120)}…` : head;
    // `compile` stamps the declaration with its 1-based source line. `LeanDef.firstToken`
    // skips a leading `@[…]` attribute, so this is the `theorem` keyword/name line.
    ctx.declHeadLines ??= new Set();
    const line = decl.line ?? locate(ctx.P.raw, stmt, 0);
    if (line == null || ctx.declHeadLines.has(line)) return;
    ctx.declHeadLines.add(line);
    ctx.warn('decl-keyword-dir', line, null, `\`theorem${name ? ` ${name}` : ''}\` in \`Lemma/\`: declare it with \`lemma\``, { stmt });
}

/**
 * `public-section`: `public section` is not used in `Lemma/`. The tree keeps the modifier only when it was
 * written (`kwargs.accessibility` is undefined for a plain `section`), so this never fires on plain sections,
 * nor on `noncomputable section` / `private section`. Theorem files may use public sections. Warn only;
 * no text fallback (AST only).
 */
function publicSection(ctx, node, inLemma) {
    const { LeanSection } = Lean.classes;
    if (!(node instanceof LeanSection) || !inLemma) return;
    const acc = node.kwargs?.accessibility;
    if (typeof acc !== 'string' || !/^public\b/.test(acc)) return;
    ctx.warnAst('public-section', node,
        '`public section` is not used in `Lemma/`: declare `@[path] private lemma main` at the top level instead',
        1, null, null, { col: 1 });
}

/**
 * `public-lemma`: `public lemma` is not allowed in `Lemma/`. The tree keeps the modifier only when
 * it was written (`kwargs.accessibility` is undefined for a plain `lemma`), so Lemma files declare
 * `@[path] private lemma main` at the top level instead. Warn only; AST only.
 */
function publicLemma(ctx, node, inLemma) {
    const { LeanLemma } = Lean.classes;
    if (!(node instanceof LeanLemma) || !inLemma) return;
    const acc = node.kwargs?.accessibility;
    if (typeof acc !== 'string' || !/^public\b/.test(acc)) return;
    const name = declName(node);
    ctx.warnAst('public-lemma', node,
        '`public lemma` is not allowed in `Lemma/`: declare `@[path] private lemma main` at the top level instead',
        1, null, name ? `public lemma ${name}` : null, { col: 1 });
}

/**
 * `unused-private-lemma`: a private `lemma` / `theorem` without `@[path]` is
 * file-local, so exactly one identifier token (its declaration name) means it
 * is never referenced and can be deleted. Attributed declarations are exempt:
 * `@[path]` is the module's statement, while `@[simp]`, `@[ext]`, … can be
 * used implicitly by tactics without a textual reference. `Lemma/` paths only.
 */
function unusedPrivateLemma(ctx, tree, tokens) {
    // Private helpers in other trees may be intentionally exported through
    // namespaces, attributes, or downstream elaboration; this is a Lemma rule.
    if (!ctx.isLemmaFile) return;
    const { LeanAssign, LeanColon, LeanDecorator, LeanLemma, LeanTheorem, LeanToken } = Lean.classes;
    const counts = new Map();
    for (const node of tokens) {
        if (node instanceof LeanToken && /^[\p{L}_][\p{L}\p{N}_'.!?]*$/u.test(node.text)) {
            counts.set(node.text, (counts.get(node.text) || 0) + 1);
        }
    }
    const hasAttribute = (decl) => (decl.args || []).some((arg) => arg instanceof LeanDecorator);
    const nameOf = (decl) => {
        const known = declName(decl);
        if (known) return known;
        // Binder-free `lemma foo : T` keeps `foo` as the colon's bare lhs.
        let lhs = decl.args?.find((arg) => arg instanceof LeanAssign)?.lhs;
        while (lhs instanceof LeanAssign) lhs = lhs.lhs;
        if (lhs instanceof LeanColon) lhs = lhs.lhs;
        return lhs instanceof LeanToken ? lhs.text : null;
    };
    for (const node of walk(tree)) {
        if (!(node instanceof LeanLemma || node instanceof LeanTheorem)) continue;
        if (!/\bprivate\b/.test(node.kwargs?.accessibility ?? '')) continue;
        if (hasAttribute(node)) continue;
        const name = nameOf(node);
        if (!name || name === 'main') continue;
        if ((counts.get(name) || 0) > 1) continue;
        ctx.warnAst('unused-private-lemma', node,
            `private lemma \`${name}\` has no \`@[path]\` and is never referenced in this file; remove it`,
            1, null, { col: 1 });
    }
}

function redundantPublicTheorem(ctx, tree) {
    const { LeanSection, LeanNamespace, LeanEnd, LeanOpen, LeanTheorem } = Lean.classes;
    const scopes = [false];
    for (let node of tree.args ?? []) {
        if (node instanceof LeanSection || node instanceof LeanNamespace) {
            const modifier = node.kwargs?.accessibility ?? '';
            scopes.push(/\bpublic\b/.test(modifier) || (!/\bprivate\b/.test(modifier) && scopes.at(-1)));
        } else if (node instanceof LeanEnd) {
            if (scopes.length > 1) scopes.pop();
        } else if (scopes.at(-1)) {
            while (node instanceof LeanOpen && node.localCommand) node = node.localCommand;
            if (node instanceof LeanTheorem && /\bpublic\b/.test(node.kwargs?.accessibility ?? '')) {
                ctx.warn('redundant-public-theorem', node.line, null,
                    'omit `public` from this theorem inside a `public section`');
            }
        }
    }
}

/** Number of distinct lemma and theorem declarations in the tree. */
export function countLemmaTheoremNodes(tree) {
    const { LeanLemma, LeanTheorem } = Lean.classes;
    const seen = new Set();
    for (const n of walk(tree)) if (n instanceof LeanLemma || n instanceof LeanTheorem) seen.add(n);
    return seen.size;
}

function maxHeartbeats(ctx, node) {
    const { LeanArgsSpaceSeparated, LeanToken } = Lean.classes;
    let literal;
    if (node.arg instanceof LeanArgsSpaceSeparated) {
        const [option, value] = node.arg.args;
        if (option instanceof LeanToken && option.text === 'maxHeartbeats' && value instanceof LeanToken) {
            literal = value.text;
        }
    } else {
        // A same-line `in` command can occupy the option argument slot.
        literal = /(?:^|\s)set_option\s+maxHeartbeats\s+(\S+)\s+in\b/
            .exec(ctx.P.code[node.line - 1] ?? '')?.[1];
    }
    const digits = literal?.replaceAll('_', '');
    if (!digits || !/^(?:[0-9]+|0x[0-9a-f]+|0b[01]+|0o[0-7]+)$/i.test(digits)) return;
    const budget = BigInt(digits);
    if (budget < 1_000_000n) return;
    ctx.warn('max-heartbeats', node.line, null,
        `maxHeartbeats ${budget} is not strictly below 1000000; try ${budget / 2n}`);
}

/** Source text of a `set_option` command, without a trailing `in`. */
function setOptionText(ctx, node) {
    const line = (ctx.P?.raw?.[node.line - 1] ?? ctx.P?.code?.[node.line - 1] ?? '').trim();
    const match = /^(set_option\b.*?)(?:\s+in)?\s*$/.exec(line);
    if (match) return match[1].replace(/\s+/g, ' ');
    const reprint = String(node ?? '').trim();
    return reprint.startsWith('set_option') ? reprint : 'set_option';
}

/**
 * `set_option … in` scopes the option to the following command.
 * The parser does not stamp `local` on `LeanSetOption`, and a same-line `in`
 * is dropped from the reprint, so the source line (or a following `in`) decides.
 */
function scopedSetOption(ctx, line) {
    const code = ctx.P?.code ?? [];
    const text = code[line - 1] ?? '';
    if (/(?:^|\s)set_option\b.*\bin\s*$/.test(text)) return true;
    if (!/^\s*set_option\b/.test(text)) return false;
    for (let i = line; i < code.length; i++) {
        const next = (code[i] ?? '').trim();
        if (!next) continue;
        return /^in\b/.test(next);
    }
    return false;
}

/**
 * 1-based line of the first command after the header preamble
 * (`import` / `open` / `set_option` / `attribute` / `public section`).
 * `Infinity` when the file has no body yet.
 */
function firstBodyLine(tree) {
    const args = tree?.args ?? [];
    const className = (node) => node?.constructor?.name ?? '';
    const isTrivia = (node) =>
        className(node) === 'LeanCaret' ||
        className(node) === 'LeanLineComment' ||
        className(node) === 'LeanBlockComment';
    const isHeaderNode = (node) => {
        const name = className(node);
        if (name === 'LeanImport') return true;
        if ((name === 'LeanOpen' || name === 'LeanSetOption' || name === 'LeanAttribute') && !node.local) return true;
        return name === 'LeanSection' && String(node.accessibility ?? '') === 'public';
    };
    for (let i = 0; i < args.length; i++) {
        const node = args[i];
        if (!node) continue;
        if (i === 0 && className(node) === 'LeanToken' && node.text === 'module') continue;
        if (isTrivia(node) || isHeaderNode(node)) continue;
        return node.line ?? Infinity;
    }
    return Infinity;
}

/**
 * A bare `set_option` after the header must move into the header, unless it
 * is written as `set_option … in`.
 */
function setOptionHeader(ctx, node, bodyLine) {
    if (scopedSetOption(ctx, node.line)) return;
    if (!(node.line >= bodyLine)) return;
    const command = setOptionText(ctx, node);
    ctx.warn('set-option-header', node.line, null,
        `move \`${command}\` to the header of the Lean file, or write \`${command} in\``);
}

/** 1-based column of the first `word` on a 1-based source line, or 1. */
function keywordCol(ctx, line, word) {
    const l = ctx.P?.code?.[line - 1] ?? '';
    const at = l.search(new RegExp(`(?<![\\w.'])${word}\\b`));
    return at >= 0 ? at + 1 : 1;
}

/**
 * Tactic structure comes from the AST. Column checks use the original source.
 */
function proofStructure(ctx, tree) {
    const on = ctx.ruleEnabled;
    const wantRcases = on('tactic-rcases');
    const wantCases = on('tactic-by-cases');
    const wantByCalc = on('by-calc');
    const wantCalcBr = on('calc-in-brackets');
    const wantFrom = on('from-by');
    const wantByExact = on('by-exact');
    const wantTerm = on('term-mode-exact');
    const wantJoint = on('joint-random-symbol');
    const wantIntro = on('tactic-intro-underscores');
    if (!(wantRcases || wantCases || wantByCalc || wantCalcBr || wantFrom || wantByExact || wantTerm || wantJoint || wantIntro)) return;
    const {
        LeanTactic, LeanBy, LeanCalc, LeanParenthesis, LeanBracket, LeanSequentialTacticCombinator,
        LeanFrom, LeanStatements, LeanSemicolon, LeanArgsSpaceSeparated, LeanToken,
        LeanLemma, LeanTheorem, LeanDef, LeanAssign, LeanColon, LeanArgsCommaSeparated, LeanCaret,
    } = Lean.classes;
    const warn = (rule, node, word, msg) => {
        if (typeof node?.line !== 'number') return;
        ctx.warn(rule, node.line, keywordCol(ctx, node.line, word), msg);
    };
    const seqAfter = (n) => {
        if ((n.args || []).some((a) => a instanceof LeanSequentialTacticCombinator)) return true;
        const p = n.parent;
        if (!p?.args) return false;
        const i = p.args.indexOf(n);
        return p.args[i + 1] instanceof LeanSequentialTacticCombinator;
    };
    const nearestBracket = (n) => {
        for (let p = n.parent; p; p = p.parent) {
            if (p instanceof LeanParenthesis || p instanceof LeanBracket) return p;
        }
        return null;
    };
    const byThenCalc = (calc) => {
        if (calc.parent instanceof LeanBy) return true;
        const p = calc.parent;
        if (!(p instanceof LeanStatements) || !(p.parent instanceof LeanBy)) return false;
        const first = (p.args || []).find((a) => a && !(a instanceof LeanCaret));
        return first === calc;
    };
    for (const n of walk(tree)) {
        if (wantRcases && n instanceof LeanTactic && n.tacticName === 'rcases') {
            const arg = n.args?.[0];
            if (arg instanceof LeanColon || arg instanceof LeanArgsCommaSeparated) continue;
            warn('tactic-rcases', n, 'rcases', 'use `obtain ⟨…⟩ := h` instead of `rcases h with ⟨…⟩`');
        }
        if (wantCases && n instanceof LeanTactic && n.tacticName === 'by_cases' && !seqAfter(n)) {
            warn('tactic-by-cases', n, 'by_cases', 'use `if h : p then … else …` instead of `by_cases h : p`');
        }
        if (wantIntro && n instanceof LeanTactic && n.tacticName === 'intro') {
            const arg = n.arg ?? n.args?.[0];
            const args = arg instanceof LeanArgsSpaceSeparated
                ? (arg.args || []).filter((a) => a && !isTrivia(a))
                : [arg];
            if (args.length >= 2 && args.every((a) => a instanceof LeanToken && a.text === '_')) {
                warn('tactic-intro-underscores', n, 'intro',
                    'multiple anonymous `intro _` arguments can be simplified to `intros` (when introducing all remaining binders)');
            }
        }
        if (n instanceof LeanCalc) {
            if (wantByCalc && byThenCalc(n))
                warn('by-calc', n, 'calc', 'use `calc` directly instead of `by calc`');
            if (wantCalcBr) {
                const br = nearestBracket(n);
                if (br instanceof LeanBracket)
                    warn('calc-in-brackets', n, 'calc', '`calc` inside the `[…]` of rw/erw/simp: prove it with a separate step');
                else if (br instanceof LeanParenthesis)
                    warn('calc-in-brackets', n, 'calc', '`calc` inside `(…)` as an argument: prove it with a separate step');
            }
        }
        if (wantFrom && n instanceof LeanFrom) {
            const p = n.parent;
            const i = p?.args?.indexOf(n) ?? -1;
            const next = i >= 0 ? p.args[i + 1] : null;
            if (next instanceof LeanBy || n.arg instanceof LeanBy)
                warn('from-by', n, 'from', '`show T from by tac` → `show T by tac` (or `show T from e`)');
        }
        if (wantByExact && n instanceof LeanBy) {
            const body = n.arg ?? n.args?.[0];
            if (body instanceof LeanTactic && body.tacticName === 'exact' && body.line === n.line
                && !(n.parent instanceof LeanSemicolon))
                warn('by-exact', n, 'by', '`by exact e` → `e`');
        }
        if (wantJoint && n instanceof LeanArgsSpaceSeparated) {
            const args = (n.args || []).filter((a) => a && !(a instanceof LeanCaret));
            if (args[0] instanceof LeanToken && args[0].text === 'JointRandomSymbol' && args.length === 3) {
                const parts = [];
                const flat = (node) => {
                    let t = node;
                    while (t instanceof LeanParenthesis) t = t.arg;
                    if (t instanceof LeanArgsSpaceSeparated) {
                        const xs = (t.args || []).filter((a) => a && !(a instanceof LeanCaret));
                        if (xs[0] instanceof LeanToken && xs[0].text === 'JointRandomSymbol' && xs.length === 3) {
                            flat(xs[1]); flat(xs[2]); return;
                        }
                    }
                    const s = String(node).replace(/\s+/g, ' ').trim();
                    parts.push(s.length > 80 ? `${s.slice(0, 77)}…` : s);
                };
                flat(args[1]); flat(args[2]);
                const sug = `(${parts.join(', ')})`;
                const shown = sug.length > 180 ? `${sug.slice(0, 177)}…` : sug;
                warn('joint-random-symbol', args[0], 'JointRandomSymbol',
                    `\`JointRandomSymbol\` → \`${shown}\` (any occurrence; a nested spine on either side flattens into one tuple)`);
            }
        }
        if (wantTerm && (n instanceof LeanLemma || n instanceof LeanTheorem)) {
            const assign = n.assignment;
            const by = assign instanceof LeanAssign ? assign.rhs : null;
            if (!(by instanceof LeanBy)) continue;
            const body = by.arg ?? by.args?.[0];
            let exact = null;
            if (body instanceof LeanTactic && body.tacticName === 'exact') exact = body;
            else if (body instanceof LeanStatements) {
                // `-- proof` (and a block comment) is a sibling of the tactic, not a second tactic.
                const tacs = (body.args || []).filter((a) => a && !isTrivia(a));
                if (tacs.length === 1 && tacs[0] instanceof LeanTactic && tacs[0].tacticName === 'exact') exact = tacs[0];
            }
            if (!exact) continue;
            const arg = (exact.args || []).find((a) => a && !(a instanceof LeanCaret));
            if (!arg) continue;
            const byLine = (by._birthLine ?? by.line) - 1;
            const byCol = keywordCol(ctx, byLine + 1, 'by') - 1;
            let term = String(arg).replace(/\s+/g, ' ').trim();
            if (term.length > 60) term = `${term.slice(0, 59)}…`;
            const to = (exact.line ?? by.line) - 1;
            (ctx.termModeExact ??= []).push({ from: byLine, to, byLine, byCol });
            ctx.warn('term-mode-exact', byLine + 1, byCol + 1,
                `the proof is a single \`exact\`: use term mode — \`… :=\` (no \`by\`) / \`-- proof\` / \`  ${term}\` (the term without \`exact\`, 2-indented, as in Lemma/Random/Measurable_R.lean); this takes precedence over "prefer \`apply\` instead of \`exact\`"`);
        }
        if (wantTerm && n instanceof LeanDef) {
            const hit = defBodyExactWarning(n);
            if (!hit || typeof hit.line !== 'number') continue;
            if (hit.sameLine) {
                const byCol = keywordCol(ctx, hit.line, 'by') - 1;
                (ctx.termModeExact ??= []).push({ from: hit.line - 1, to: hit.line - 1, byLine: hit.line - 1, byCol });
            }
            warn('term-mode-exact', { line: hit.line }, 'by', hit.message);
        }
    }
}

/**
 * `+` `-` `*` `/` `++` and `*ᵥ` whose right operand starts on a later line and is
 * indented past the operator. `*ᵥ` is a `LeanMul` with subscript `ᵥ`. The tree
 * records the split (`rhs.line` after the lhs, `rhs.indent` greater than the
 * operator node). `opLeadIndent` is the column when the operator itself opens
 * the next line (`x * a.cos\n    + b.sin` as one `LeanAdd`).
 */
function arithRhsBreak(ctx, tree) {
    if (!ctx.ruleEnabled('proof-binop-newline') || !tree) return;
    const { LeanAdd, LeanSub, LeanMul, LeanDiv, LeanAppend, Lean_cdotp } = Lean.classes;
    const warnedLine = (line) => (ctx.warnings || []).some((w) => w.rule === 'proof-binop-newline' && w.line === line);
    for (const n of walk(tree)) {
        const arith = n instanceof LeanAdd || n instanceof LeanSub || n instanceof LeanDiv || n instanceof LeanMul || n instanceof LeanAppend
            || (!!Lean_cdotp && n instanceof Lean_cdotp);
        if (!arith) continue;
        if (n instanceof Lean_cdotp && n.lhs instanceof Lean.classes.LeanCaret)
            throw new Error(`[lean.js] ${ctx.file ?? '<input>'}:${n.line}: missing left operand of ${n.operator}. Report this to @parser.`);
        const lhsEnd = Lean.lastSourceLine(n.lhs);
        const rhsLine = n.rhs?.line;
        const rhsIndent = n.rhs?.indent;
        if (!(lhsEnd >= 0 && typeof rhsLine === 'number' && rhsLine > lhsEnd)) continue;
        if (typeof n.opLeadIndent === 'number') {
            if (warnedLine(rhsLine)) continue;
            ctx.warn('proof-binop-newline', rhsLine, n.opLeadIndent + 1,
                `line starts with \`${n.operator}\`: keep the binary operator on the previous line (no line break before \`${n.operator}\`)`);
            continue;
        }
        if (typeof rhsIndent === 'number' && typeof n.indent === 'number' && rhsIndent <= n.indent) continue;
        const spell = n.operator;
        const src = ctx.P?.raw?.[lhsEnd - 1] ?? '';
        const at = src.lastIndexOf(spell);
        ctx.warn('proof-binop-newline', lhsEnd, at >= 0 ? at + 1 : 1,
            `line ends with \`${spell}\`: keep the right operand on this line (do not indent it after \`${spell}\`)`);
    }
}

/** Operand of `a ++ b`. Unary minus is tighter than `++`, so `(-x[d:])` prints as `-x[d:]`. */
function finAppendOperand(node) {
    const { LeanParenthesis, LeanNeg } = Lean.classes;
    if (node instanceof LeanParenthesis) {
        const inner = node.arg ?? node.args?.[0];
        if (inner instanceof LeanNeg) return String(inner).trim().replace(/\s+/g, ' ');
    }
    return String(node).trim().replace(/\s+/g, ' ');
}

/**
 * `fin-append-infix`: `Fin.append a b` is `a ++ b`.
 * `Instance/Data/Fin/Append.lean` defines `instHAppendFinFun` as `⟨Fin.append⟩`.
 * `Fin.append_left` / `Fin.append_right` are different names, not this application.
 */
function finAppendInfix(sink, node) {
    const { LeanArgsSpaceSeparated, LeanProperty, LeanToken } = Lean.classes;
    if (!(node instanceof LeanArgsSpaceSeparated) || node.args?.length !== 3) return;
    const head = node.args[0];
    if (!(head instanceof LeanProperty)) return;
    const [obj, field] = head.args || [];
    if (!(obj instanceof LeanToken) || obj.text !== 'Fin') return;
    if (!(field instanceof LeanToken) || field.text !== 'append') return;
    const left = finAppendOperand(node.args[1]);
    const right = finAppendOperand(node.args[2]);
    sink.warnAst('fin-append-infix', node,
        `write \`${left} ++ ${right}\` instead of \`Fin.append\` (\`HAppend\` instance \`instHAppendFinFun\`)`,
        1);
}

/**
 * Warn on `set_option linter.unusedTactic false`, including the local
 * `set_option linter.unusedTactic false in` form (both parse as `LeanSetOption`).
 * Not an AGENTS.md rule (user request).
 */
function unusedTacticOption(ctx, node) {
    const { LeanArgsSpaceSeparated, LeanToken } = Lean.classes;
    const arg = node.arg;
    if (!(arg instanceof LeanArgsSpaceSeparated) || arg.args?.length !== 2) return;
    const [option, value] = arg.args;
    if (String(option).trim() !== 'linter.unusedTactic') return;
    if (!(value instanceof LeanToken) || value.text !== 'false') return;
    ctx.warn('unused-tactic-option', node.line, null,
        'avoid `set_option linter.unusedTactic false`; fix the underlying tactic instead of disabling the unused-tactic linter');
}

/**
 * `if decide p then a else b` → `if p then a else b`.
 * The parser represents a bare `decide` condition as a `LeanTactic` with
 * `tacticName === 'decide'`; a parenthesized `(decide p)` is a regular
 * two-argument application. Not an AGENTS.md rule (user request via Tensor).
 */
function ifDecide(sink, node) {
    const { LeanIte, LeanTactic, LeanParenthesis, LeanArgsSpaceSeparated, LeanToken } = Lean.classes;
    if (!(node instanceof LeanIte)) return;
    let cond = node.if;
    while (cond instanceof LeanParenthesis) cond = cond.arg;
    let arg = null;
    if (cond instanceof LeanTactic && cond.tacticName === 'decide') {
        arg = (cond.args || []).find((a) => a && !(a instanceof LeanToken && a.text === 'decide'));
    } else if (cond instanceof LeanArgsSpaceSeparated && cond.args?.length === 2
        && cond.args[0] instanceof LeanToken && cond.args[0].text === 'decide') {
        arg = cond.args[1];
    }
    if (!arg) return;
    sink.warnAst('if-decide', node,
        '`if decide p then a else b` can be simplified to `if p then a else b` (the proposition condition gets an implicit `Decidable` instance)',
        1);
}

/**
 * `decl-grouping`: module-level `lemma` and `def` statements form two blocks.
 * A def-like declaration (a `LeanDef` that is no `lemma` / `theorem`: `def`,
 * `noncomputable def`, `abbrev`, …) may come before or after the lemma block,
 * but not between two lemmas, which splits the lemma block. A leading or
 * trailing def block is allowed. Nested `def`s inside proofs are out of scope.
 * Not an AGENTS.md rule (user request via Tensor).
 */
function declGrouping(sink, tree) {
    const { LeanDef, LeanLemma, LeanAbbrev, LeanInstance, LeanClass, LeanStructure, LeanInductive, LeanMacro, LeanSyntax, LeanNotation, LeanInitialize, LeanMacroRules, LeanElabRules } = Lean.classes;
    const kindOf = new Map([
        [LeanAbbrev, 'abbrev'], [LeanInstance, 'instance'], [LeanClass, 'class'],
        [LeanStructure, 'structure'], [LeanInductive, 'inductive'], [LeanMacro, 'macro'],
        [LeanSyntax, 'syntax'], [LeanNotation, 'notation'], [LeanInitialize, 'initialize'],
        [LeanMacroRules, 'macro_rules'], [LeanElabRules, 'elab_rules'],
    ]);
    const decls = [];
    for (const command of tree.args ?? []) {
        const arg = command.localCommand ?? command;
        if (arg instanceof LeanLemma) decls.push({ lemma: true, node: arg });
        else if (arg instanceof LeanDef) decls.push({ lemma: false, node: arg });
    }
    const first = decls.findIndex((d) => d.lemma);
    const last = decls.findLastIndex((d) => d.lemma);
    if (first < 0) return;
    for (let i = first + 1; i < last; i++) {
        const d = decls[i];
        if (d.lemma) continue;
        const kind = kindOf.get(d.node.constructor) ?? 'def';
        const name = declName(d.node);
        sink.warnAst('decl-grouping', d.node,
            `${name ? `\`${kind}\` \`${name}\`` : `a \`${kind}\``} sits between \`lemma\` declarations: move all non-lemma declarations into one block before the lemmas so the two kinds do not interleave`,
            1);
    }
}

/**
 * `(have := e; P) ∧ Q`: the `have` belongs outside the conjunction, so both
 * sides can use it. A proof `have` sits in `LeanStatements` and is not inside `∧`.
 */
function haveOutsideAnd(ctx, node) {
    const { LeanHave, Lean_land, LeanStatements, LeanAssign, LeanLemma, LeanTheorem } = Lean.classes;
    if (!(node instanceof LeanHave)) return;
    for (let p = node.parent; p; p = p.parent) {
        if (p instanceof Lean_land) {
            ctx.warnAst('have-outside-and', node,
                '`have` is inside `∧`: move it outside the conjunction',
                1);
            return;
        }
        if (p instanceof LeanStatements || p instanceof LeanAssign || p instanceof LeanLemma || p instanceof LeanTheorem) return;
    }
}

/**
 * `@f Ω α _ _ π …` passes implicit arguments as positional `_`. Named arguments,
 * `f (_ := _)`, keep the explicit and implicit arguments readable. The rule
 * applies to any function. A call with no positional `_` is left alone.
 */
function namedArgs(ctx, node) {
    const { LeanArgsSpaceSeparated, LeanToken } = Lean.classes;
    if (!(node instanceof LeanArgsSpaceSeparated) || node.args.length < 2) return;
    const head = String(node.args[0] ?? '').trim();
    if (!head.startsWith('@')) return;
    const hole = node.args.slice(1).some((arg) => arg instanceof LeanToken && arg.text === '_');
    if (!hole) return;
    ctx.warnAst('named-args', node,
        `use \`${head.slice(1)} (_ := _)\` with explicit or implicit arguments`,
        1);
}

export function astRules(ctx, tree) {
    proofStructure(ctx, tree);
    arithRhsBreak(ctx, tree);
    const enabled = ctx.ruleEnabled;
    const notation = {
        dot: enabled('dot-notation'),
        cube: enabled('prefer-cube-root'),
        imaginary: enabled('prefer-imaginary-unit'),
        pi: enabled('prefer-pi'),
        sincos: enabled('prefer-sin-cos'),
        sumDot: enabled('prefer-sum-dot'),
        maxDot: enabled('prefer-max-dot'),
        factorialDot: enabled('prefer-factorial-dot'),
        sqrt: enabled('prefer-sqrt-notation'),
        heq: enabled('prefer-infix-heq'),
        finProof: enabled('fin-getelem-proof'),
        natApp: enabled('nat-getelem-app') && ctx.scan.imports.some(({ module }) =>
            module === 'Instance.GetElem.FunctionNat.Nat.Type.Fun_True' ||
            module === 'Theorem.GetElem.EqGet.Nat.FunctionNat'),
        transpose: enabled('matrix-transpose'),
        matrixOf: enabled('matrix-of-stack'),
        vecCons: enabled('matrix-veccons-vstack'),
        mulvec: enabled('matrix-mulvec'),
        product: enabled('dot-product'),
    };
    const checkNotation = Object.values(notation).some(Boolean);
    const singletonRow = enabled('singleton-row-coercion');
    const asciiLe = enabled(asciiLeRule);
    const editedTerms = new Map();
    const parseEditedTerm = (text) => {
        if (!editedTerms.has(text)) editedTerms.set(text, parseTermNode(text));
        return editedTerms.get(text);
    };
    if (enabled('redundant-public-theorem')) redundantPublicTheorem(ctx, tree);
    if (enabled('unused-private-lemma')) unusedPrivateLemma(ctx, tree, walk(tree));
    const { LeanStatements, LeanArgsNewLineSeparated, LeanLemma, LeanTheorem, LeanDef, LeanLet, LeanSection, LeanSetOption } = Lean.classes;
    // findings are emitted in source order (pre-order index of the quoted node) so that `ctx.warnAst` can locate
    // each statement with a forward-moving cursor
    const order = new Map();
    const found = [];
    const lemmaFile = enabled('decl-keyword-dir') && isLemmaPath(ctx.file);
    const inLemma = isLemmaPath(ctx.file);
    const setOptionBodyLine = enabled('set-option-header') ? firstBodyLine(tree) : Infinity;
    // `quoteAs`: text to quote instead of the node's own reprint (the node still fixes the source order)
    const sink = { warnAst(rule, node, msg, maxLines, follow, quoteAs, extra, sequential = false) {
        if (enabled(rule)) found.push({ rule, node, msg, maxLines, follow, quoteAs, extra, sequential });
    } };
    for (const node of walk(tree)) {
        order.set(node, order.size);
        if (asciiLe && isAsciiComparison(node)) ctx.warn(asciiLeRule, node.line, null, asciiLeMessage);
        if (singletonRow && node instanceof Lean.classes.LeanStack) {
            const bound = node.bound;
            if (bound instanceof Lean.classes.Lean_lt && bound.lhs.text === '_' && bound.rhs.text === '1') {
                // Availability of the coercion is deliberately not assumed.
                sink.warnAst('singleton-row-coercion', node,
                    'use an existing or pending `Coe α (Fin 1 → α)` instance to lift `v : α` to `Fin 1 → α`', 1);
            }
        }
        if (node instanceof LeanDef) {
            const anchor = declName(node);
            found.push({ anchor, node });
            if (enabled(attributeRule)) {
                const hit = inlineAttribute(node, anchor);
                if (hit) ctx.warn(attributeRule, hit.line, null, hit.message);
            }
        }
        if (lemmaFile && node instanceof LeanTheorem) declKeywordDir(ctx, node);
        if (node instanceof LeanLemma || node instanceof LeanTheorem) {
            if (enabled('public-lemma')) publicLemma(sink, node, inLemma);
            if (enabled('given-implicit-dep') || enabled('given-prop-consecutive')) {
                const bs = givenBinders(node);
                if (enabled('given-implicit-dep')) givenImplicitDep(sink, node, bs);
                if (enabled('given-prop-consecutive')) givenPropConsecutive(sink, bs);
            }
            // comparisons are style, so only the signature (given hypotheses + conclusion) is checked; proof
            // bodies (`have`, `show`, `rw`, `simp`, `exact`, …) may legitimately compare against a literal
            if (enabled('literal-comparison')) {
                for (const signatureNode of walk(node.assignment?.lhs)) {
                    literalComparison(sink, signatureNode);
                }
            }
            if (enabled('fin-getelem-app')) finGetElemApp(ctx, sink, node);
            if (enabled('matrix-shape-notation')) matrixShapeNotation(ctx, sink, node);
            if (enabled('matrix-binder-name')) matrixBinderName(ctx, sink, node);
            if (checkNotation) scopedNotation(ctx, sink, node, notation);
        }
        else if (node instanceof LeanDef) {
            if (checkNotation) scopedNotation(ctx, sink, node, notation);
        }
        else if (node instanceof LeanStatements || node instanceof LeanArgsNewLineSeparated) {
            if (enabled('have-inline-once')) haveInlineOnce(sink, node);
        }
        else if (node instanceof LeanLet) {
            if (enabled('have-outside-and')) haveOutsideAnd(sink, node);
            if (enabled('tactic-haveI') || enabled('tactic-letI')) instanceVariant(sink, node);
            if (enabled('let-fun-binder')) letFunBinder(sink, node);
            if (enabled('calc-after-assign')) calcAfterAssign(sink, node);
            if (enabled('have-underscore')) haveUnderscore(sink, node);
        }
        else if (node instanceof LeanSection) {
            if (enabled('public-section')) publicSection(sink, node, inLemma);
        }
        else if (node instanceof LeanSetOption) {
            if (enabled('max-heartbeats')) maxHeartbeats(ctx, node);
            if (enabled('set-option-header')) setOptionHeader(ctx, node, setOptionBodyLine);
            if (enabled('unused-tactic-option')) unusedTacticOption(ctx, node);
        }
        else {
            if (enabled('named-args')) namedArgs(sink, node);
            if (enabled('fin-append-infix')) finAppendInfix(sink, node);
            if (enabled('angle-by-multiline')) angleByMultiline(sink, node);
            if (enabled('if-decide')) ifDecide(sink, node);
            if (enabled('paren-getelem')) parenGetElem(sink, node);
            if (enabled('fin-index-val')) finIndexVal(sink, node);
            if (enabled('getelem-explicit-app')) getelemExplicitApp(sink, node);
            if (enabled('paren-apparg')) parenAppArg(sink, node);
            if (enabled('paren-redundant-proj')) parenRedundantProj(sink, node);
            if (enabled('paren-redundant-type')) parenRedundantType(sink, node);
            if (enabled('paren-redundant-sum-sub')) parenRedundantSumSub(sink, node);
            if (enabled('paren-redundant-pow')) parenRedundantPow(sink, node);
            if (enabled('paren-redundant-binder')) parenRedundantBinder(sink, node);
            if (enabled('paren-redundant-arith')) parenRedundantArith(sink, node, parseEditedTerm);
            if (enabled('paren-redundant-ascription')) parenRedundantAscription(sink, node, parseEditedTerm);
            if (enabled('prefer-unicode-type')) preferUnicodeType(sink, node);
            if (enabled('prefer-unicode-pow')) preferUnicodePow(sink, node);
            if (enabled('range-binder')) rangeBinder(sink, node);
        }
    }
    if (inLemma && enabled('decl-grouping')) declGrouping(sink, tree);
    found.sort((a, b) => order.get(a.node) - order.get(b.node));
    // Identical reprints (`Fin.ropeEven t` at lines 13 and 17) need their own lines: the
    // n-th `sequential` finding with a given text lands on the n-th exact source occurrence.
    // Search the comment-blanked source so a mention inside a `/-- … -/` doc string does not
    // steal the line from the actual application (e.g. `Fin.castAdd d t` documented then used).
    const seqState = new Map();
    for (const f of found) {
        if (f.sequential) {
            const text = f.quoteAs ?? quote(f.node, 120, 1);
            // `compile` stamps the node with its source line; the text search below is only
            // needed for a synthetic quote with no source node.
            if (f.node?.line != null) {
                ctx.astCursor = f.node.line - 1;
                ctx.warn(f.rule, f.node.line, null, f.msg, { stmt: text });
                continue;
            }
            const key = collapse(text.split('\n')[0]);
            // resume at the character offset just past the previous hit, so a repeated reprint on the
            // same line still finds its own occurrence (`Fin.ropeEven t = Fin.ropeEven t`)
            const state = seqState.get(text) ?? { from: 0, offset: 0, lastLine: null };
            let line = null;
            for (let i = state.from; i < ctx.P.code.length; i++) {
                const hay = collapse(ctx.P.code[i]);
                const at = hay.indexOf(key, i === state.from ? state.offset : 0);
                if (at < 0) continue;
                line = i + 1;
                state.from = i;
                state.offset = at + key.length;
                break;
            }
            // reprint no longer locatable: stay on the previous hit's line rather than emitting `null`
            if (line == null) line = state.lastLine;
            else state.lastLine = line;
            seqState.set(text, state);
            if (line != null) ctx.astCursor = line - 1;
            ctx.warn(f.rule, line, null, f.msg, { stmt: text });
            continue;
        }
        if (!('anchor' in f)) ctx.warnAst(f.rule, f.quoteAs != null ? { toString: () => f.quoteAs } : f.node, f.msg, f.maxLines, f.follow, f.extra);
        else {
            // a declaration: restart the search at its line (from the text scanner) so repeated binders resolve per lemma
            const d = ctx.decls.find((x) => x.name === f.anchor && x.line >= ctx.astCursor);
            if (d) ctx.astCursor = d.line;
        }
    }
}

/**
 * Line of a quoted statement: the first source line at or after `from` (0-based) whose whitespace-free text
 * contains the statement's whitespace-free first line. Returns a 1-based line or null.
 */
export function locate(raw, stmt, from = 0, follow = null) {
    const first = collapse(stmt.split('\n')[0].replace(/…$/, ''));
    if (!first) return null;
    const lines = raw.map(collapse);
    if (follow) {
        // the statement whose next statement (`follow`, first line) starts within its reprinted span (+2 lines)
        const next = collapse(follow.split('\n')[0].replace(/…$/, '')).slice(0, 40);
        const span = String(stmt).split('\n').length + 2;
        for (let i = Math.max(0, from); i < lines.length; i++) {
            if (!lines[i].includes(first.slice(0, 40))) continue;
            for (let k = i + 1; k <= i + span && k < lines.length; k++) if (lines[k].includes(next)) return i + 1;
        }
    }
    // the reprint can differ from the source (`fun x =>` vs `↦`, spacing): fall back to shorter prefixes
    for (const n of [first.length, 40, 24, 12]) {
        if (n > first.length || (n < first.length && n < 8)) continue;
        const key = first.slice(0, n);
        for (let i = Math.max(0, from); i < lines.length; i++) if (lines[i].includes(key)) return i + 1;
    }
    return null;
}
