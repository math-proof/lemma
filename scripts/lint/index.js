/**
 * Lemma linter: the mechanically checkable style rules of `AGENTS.md` as compiler WARNINGS (never errors).
 *
 * `lintLean(source, opts)` → warnings `{ type: 'warning', rule, line, col, code, info }`, sorted by line.
 * `info` reads `[rule-id] <what to change> (AGENTS.md: "<rule>")`.
 * Warnings never change a lemma's status, `scripts/lint.js`'s exit code, or the database row (`render2vue.js` puts them
 * in `code.warning`, which is not saved).
 *
 * Text rules run on the comment / string-blanked source (see `scan.js`); AST rules use the 1-based
 * `node.line` stamped by `compile` (`server/parser/lean.js`).
 */
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { listLemmaTopLevelDirs } from '../../server/lean/lemmaSections.js';
import { prepare, findDecls } from './scan.js';
import { scanImportsAndOpens, headerSpacing, openHeader, attributeHeader, openSection, openDuplicate, openMerge, openPrefix, openHiding, openDottedSelection, attrDocstring, dates, declKeywordDirText, declKeywordLemmaText, blankSublemmas, lemmaNamespace, pathPrivate, lemmaMainName, unicodeTypeNotation } from './headerRules.js';
import { signatureRules } from './signatureRules.js';
import { indentRules, proofRules, underscoreNameRule } from './proofRules.js';
import { attrRules } from './attrRules.js';
import { AST_RULES, parseAst, astRules, quote, locate } from './astRules.js';

const Q = {
    indent: 'code layout strictly 2-indented',
    order: 'before the `given` section, list in order: line(s) of standalone instances (instImplicit), line(s) of implicit binder(s) and their dependent instances (instImplicit) on the same line, line(s) of bare implicit binders',
    deflt: 'default arguments should be put within the `given` section',
    explicitAbove: 'explicit binders `(…)` (hypotheses and given-section expressions) sit under `-- given`; type binders `{…}` / `⦃…⦄` and instance binders `[…]` stay above it',
    givenInst: 'a named instance binder `[h : T]` is written `(h : T)` under `-- given`; unnamed `[T]` stays above `-- given`; never `(h : … := by infer_instance)` or any `(h : T := by tactic)`',
    combine: 'arguments of the same type should be combined, eg: {a b: Type} or (a b: Type)',
    given: 'partition the lemma into `-- given`, `-- imply`, and `-- proof` (hypotheses under `given`, conclusion under `imply`, tactics under `proof`)',
    imply: 'conclusion must be put within the `imply` section',
    proof: 'proof body must be put within the `proof` section',
    binop: 'binary operators `+` `-` `*` `/` `++` should not be followed by an indented line; `:` `=` `≠` `>` `<` `≥` `≤` should not start an indented line',
    bullet: 'After a bullet tactic (`·`), put the next statement on a new line when that branch contains more than one step.',
    swap: 'Use `obtain` instead of `rcases`, `if … then … else …` instead of `by_cases` (if it is not followed by `<;>`), `have` instead of `haveI`, and `let` instead of `letI`.',
    haveOnce: 'inline `have` without introducing `show` if it is referenced only once, e.g.: prefer `apply` instead of `exact`, perhaps by creating some holes.',
    calc: 'use `calc` instead of `by calc`, start `calc` with `_`',
    calcIn: 'avoid `calc` within [] block of `rw`/`erw`/`simp`, or within () as arguments',
    parenBy: 'no multi-line tactics inside parentheses, the tactic within compact type-ascribed `by` term (by tactic : Type) should be one-liner with no `;`',
    fromBy: 'follow `show` with `from`/`by` instead of `from by`',
    byExact: '`by exact expr` should be simplifed to `expr`',
    hole: 'use `_` as unused binders or unnamed holes, prefer `_` instead of `?_`/`?identifier`/`_identifier`',
    date: 'date created must be today, if date updated is the same as date created, it should be omitted.',
    dateSp: 'exactly two blank lines before `-- created on`',
    openSec: 'use `open Section` if lemmas from that Section are imported',
    openDup: 'simplify `open` statements',
    openPrefix: 'after `open Section`, prefer the short lemma name when unambiguous',
    headerSp: '`import` / `open` / `set_option` / `attribute` / `public section` are contiguous (no blank lines between them), then exactly two blank lines before the rest of the file',
    heartbeats: '`set_option maxHeartbeats` (and other elaborator heartbeat budgets) may be set or raised to any value strictly below 1000000. 1000000 and above stay disallowed.',
    mp: 'For `LHS.is.RHS` tagged with `@[mp]` / `@[mpr]`, prefer the generated one-direction lemmas `RHS.of.LHS` / `LHS.of.RHS` over calling `.mp` / `.mpr` on the iff.',
    comm: 'For `LHS.eq.RHS` tagged with `@[comm]`, prefer the generated commutative lemma `RHS.eq.LHS` over `simp [← LHS.eq.RHS]` or `rw [LHS.eq.RHS.symm]`.',
    declDir: 'Never put a `theorem` in `Lemma/`.', // removed from AGENTS.md: this warning checks it
    declKindLemma: '`instance` / `class` / `structure` / `macro` / `syntax` declarations are not allowed in `Lemma/` files.', // removed from AGENTS.md: this warning checks it
    docstring: 'Run `node scripts/docstring.js <leanFile>` if necessary. It\'ll generate the attribute docstring list if the lemma uses attributes other than `@[path]`.',
    pathPrivate: 'in a file that does not begin with `module`, every `@[path]` declaration must be `private`; module files use `public` / `private` visibility instead',
};

/** rule id → AGENTS.md quote */
export const RULES = {
    'indent-odd': Q.indent,
    'indent-deep': Q.indent,
    'binder-auto-bound': null, // not an AGENTS.md rule (user request): omit `{α : Type*}` / `⦃α : Sort*⦄` / `{α : Type}` before `-- imply`
    // not an AGENTS.md rule (user request): data-variable names must be one math letter (plus tail), or `x_length`
    'binder-math-name': null,
    'binder-order': Q.order,
    'binder-dep-inst': Q.order,
    'binder-grouping': Q.order,
    // not an AGENTS.md rule yet: prefer [NeZero (n : ℕ)] over {n : ℕ} [NeZero n] for ℕ/ℤ/ℚ/ℝ/ℂ (Body via Real)
    'binder-nezero-fuse': null,
    'binder-nat-pos': null,
    'binder-explicit-fact': null,
    'default-arg-given': Q.deflt,
    'explicit-above-given': Q.explicitAbove,
    // not an AGENTS.md rule: an explicit `-- given` binder that a later hypothesis mentions is an implicit above `-- given`
    'given-implicit-dep': null,
    'given-inst': Q.givenInst,
    // not an AGENTS.md rule (user request): a proposition type must not take `(h : P := e)`
    'prop-default-arg': null,
    'inst-under-given': Q.givenInst,
    // not an AGENTS.md rule (user request): `{x : α}` / `⦃x : α⦄` after `-- given` move above it
    'implicit-under-given': null,
    // not an AGENTS.md rule (user request): the page typesets only the first run of `given` propositions
    'given-prop-consecutive': null,
    // not an AGENTS.md rule: numbered `h₀`/`h0`… in `-- given` must start at 0 with no gaps, and lower indices must appear earlier
    'given-hyp-index': null,
    // not an AGENTS.md rule: drop redundant `({…} : Set _)` on the LHS of ⊆/⊂/∈/… in `-- given`
    'redundant-set-ascription': null,
    // not an AGENTS.md rule (user request): unused `-- given` hypothesis should be dropped, even if already `_`
    'given-unused': null,
    // not an AGENTS.md rule (user request via Random): unused named instImplicit `[h : T]` → anonymous `[T]`;
    // uses count only in later signature binders / `-- given` / `-- imply`, not the proof
    'inst-unused': null,
    // not an AGENTS.md rule (user request via Random): semicolon-separated `-- imply` statements → omit `;` and use a newline
    'imply-semicolon': null,
    // not an AGENTS.md rule (user request via Random): unused named `let` / `have` in `-- imply` → drop the name
    // (`let h : T :=` → `let : T :=`); uses count in the rest of `-- imply` and the `-- proof`
    'imply-unused': null,
    'binder-combine': Q.combine,
    'section-given': Q.given,
    // not an AGENTS.md rule: a `-- given` with no binders under it should be deleted
    'section-given-empty': null,
    'section-imply': Q.imply,
    'section-proof': Q.proof,
    // not an AGENTS.md rule yet: bare `:=` / `-- proof` / `by` → write `:= by` then `-- proof` (standing Body rule)
    'assign-by-proof': null,
    // not an AGENTS.md rule: no empty lines inside the proof body (enforced by the linter)
    'proof-blank-line': null,
    // not an AGENTS.md rule: exactly one blank line between consecutive private lemmas
    'blank-sublemmas': null,
    // not an AGENTS.md rule yet: namespaces/sections/variables/universes within Lemma/ are not allowed (standing Body rule)
    'lemma-namespace': null,
    'lemma-public-alias': null,
    'inline-declaration-attribute': null,
    // not an AGENTS.md rule (user request): `public section` is not used in `Theorem/` files, which
    // publish through `@[path] theorem main`; warn only (deleting it can make bare declarations private)
    // not an AGENTS.md rule (user request): `public lemma` is not allowed in `Lemma/`
    'public-lemma': null,
    'public-section': null,
    'redundant-public-theorem': null,
    'proof-binop-newline': Q.binop,
    'bullet-newline': Q.bullet,
    'tactic-rcases': Q.swap,
    'tactic-by-cases': Q.swap,
    'tactic-haveI': Q.swap,
    'tactic-letI': Q.swap,
    // not an AGENTS.md rule: `let x : A → B := fun a => e` → `let x (a : A) : B := e`
    'let-fun-binder': null,
    // not an AGENTS.md rule (user request): the warning text carries the reason
    'calc-after-assign': null,
    // not an AGENTS.md rule (user request): `(x[t])` / `(x[t:])` -> drop the parens
    'paren-getelem': null,
    // not an AGENTS.md rule (user request via Random): prefer bare `y[i]` over `y[i.val]` / `y[↑i]` (Fin index)
    'fin-index-val': null,
    // not an AGENTS.md rule (user request): `f (x)` / `path (s)` -> drop the parens
    'paren-apparg': null,
    // not an AGENTS.md rule (user request): `(x.exp).sum` -> `x.exp.sum`
    'paren-redundant-proj': null,
    // not an AGENTS.md rule (user request): `(h : (T))` -> drop redundant parens around binder type
    'paren-redundant-type': null,
    // not an AGENTS.md rule (Body via Real / @js): ASCII Nat/Int/Rat/Real/Complex/Hyperreal in binder/ascription → Unicode
    'prefer-unicode-type': null,
    // not an AGENTS.md rule (user request): `x ^ 2` / `x ^ 3` / `x ^ 4` → `x²` / `x³` / `x⁴`
    'prefer-unicode-pow': null,
    'prefer-cube-root': null,
    'prefer-imaginary-unit': null,
    'prefer-pi': null,
    'prefer-sin-cos': null,
    // not an AGENTS.md rule (user request via Matrix): `Nat.factorial i` -> `(i : ℕ).factorial` for a Fin index
    'prefer-factorial-dot': null,
    'prefer-infix-heq': null,
    // Notation/AGENTS.md: prefer `√` (`Root.sqrt`) over `Real.sqrt` at call sites
    'prefer-sqrt-notation': null,
    // not an AGENTS.md rule (user request): literal on the right for simple values,
    // on the left for binary/named-function values; reverse the relation when swapping sides
    'literal-comparison': null,
    // not an AGENTS.md rule (user request): a `Finset.range` binder (big operator or `∀`/`∃`) is written with `<`
    'range-binder': null,
    // not an AGENTS.md rule (user request): `Fin.ropeEven t` → `t.ropeEven` when `t : Fin _`
    'dot-notation': null,
    // not an AGENTS.md rule (user request via Matrix/Body): `a - (∑ …)` -> drop parens around ∑/∏ RHS of `-`
    'paren-redundant-sum-sub': null,
    // not an AGENTS.md rule (user request via Random / @js): `((sub) ^ 2)` -> drop outer parens around pow
    'paren-redundant-pow': null,
    // not an AGENTS.md rule (user request via Random / @js): `∀ (k : ℕ), b` / `∃ (k : ℕ), p` / `fun (k : ℕ) => b`
    // -> drop the parens (single typed binder only)
    'paren-redundant-binder': null,
    // not an AGENTS.md rule (user request via Hyperreal / Body): needless arith operand parens
    'paren-redundant-arith': null,
    // not an AGENTS.md rule (user request via Real / Softmax): `((e) : T)` -> `(e : T)`; `((e : T))` -> `(e : T)`
    'paren-redundant-ascription': null,
    'have-inline-once': Q.haveOnce,
    // not an AGENTS.md rule (Body via Tensor): lean.js/linter warning; message carries the reason
    'have-underscore': null,
    // not an AGENTS.md rule (user request via Random): `have` inside `∧` -> move it outside the conjunction
    'have-outside-and': null,
    // not an AGENTS.md rule (user request via Random): `@f … _ …` -> named `(_ := _)` arguments
    'named-args': null,
    'by-calc': Q.calc,
    'calc-start-underscore': Q.calc,
    // not an AGENTS.md rule: bare `calc`; every `_` step at calc+2 (enforced by the linter)
    'calc-underscore-align': null,
    // not an AGENTS.md rule: `_ =` not alone — RHS on same line (enforced by the linter)
    'calc-underscore-rhs': null,
    'calc-in-brackets': Q.calcIn,
    'paren-by-multiline': Q.parenBy,
    'paren-by-semicolon': Q.parenBy,
    // not an AGENTS.md rule (user request via Tensor): no multiline `by` as a direct `⟨…⟩` argument
    'angle-by-multiline': null,
    'from-by': Q.fromBy,
    'by-exact': Q.byExact,
    // not an AGENTS.md rule (user request): a single-`exact` proof → term mode; the warning text carries the layout
    'term-mode-exact': null,
    // not AGENTS.md rules (user request): the warning text carries the reason
    'rw-exact': null,
    'show-multiline': null,
    'joint-random-symbol': null,
    'hole-question': Q.hole,
    'binder-underscore-name': Q.hole,
    'date-created-missing': Q.date,
    'date-created-changed': null,
    'date-updated-same': Q.date,
    'date-updated-stale': 'Set `-- updated on` to today when you modify a lemma created on an earlier date.',
    'date-updated-backward': null,
    'date-order': Q.date,
    'date-spacing': Q.dateSp,
    'open-section': Q.openSec,
    'open-duplicate': Q.openDup,
    'open-merge': Q.openDup,
    // not an AGENTS.md rule (user request via Hyperreal / Body): open hiding/renaming banned under Lemma/
    'open-hiding': null,
    'open-dotted-selection': null,
    'open-prefix': Q.openPrefix,
    'header-spacing': Q.headerSp,
    // not an AGENTS.md rule (user request): top-level `attribute` commands must be in the header section so MySQL stores them
    'attribute-header': null,
    'max-heartbeats': Q.heartbeats,
    // not an AGENTS.md rule (user request): a bare `set_option` after the header
    // must move into the header, unless written as `set_option … in`
    'set-option-header': null,
    'attr-mp': Q.mp,
    'attr-comm': Q.comm,
    'attr-docstring': Q.docstring,
    // not an AGENTS.md rule: a `--` prose comment left outside the generated `/-- … -/` block is not lemma documentation
    'attr-docstring-prose': null,
    // not an AGENTS.md rule: keep a local wrapper (`set_option … in` / `open … in`) attached to its declaration docstring
    'attr-docstring-spacing': null,
    'decl-keyword-dir': Q.declDir,
    'decl-keyword-lemma': Q.declKindLemma,
    // not an AGENTS.md rule (user request): keep module-level `def`s and `lemma`s in two contiguous blocks
    'decl-grouping': null,
    'path-private': Q.pathPrivate,
    // not an AGENTS.md rule (user request): an unreferenced private helper without `@[path]` is dead code
    'unused-private-lemma': null,
    'lemma-main-name': 'Lemma convention: every Lemma file must have a `lemma main` attributed with `@[path]` (helpers keep their descriptive names)',
    'fin-getelem-app': 'Notation convention: prefer `f[t]` getElem indexing over `f t` for a Fin-indexed function / Fin-indexed matrix',
    'fin-getelem-proof': "Prefer X[i]'(hi) over an explicit Fin constructor in a matrix or function lookup",
    'nat-getelem-app': 'Prefer a[n] for nondependent Nat-indexed functions with GetElem',
    'singleton-row-coercion': 'Prefer a coercion from α to Fin 1 → α for anonymous singleton stacks',
    'matrix-transpose': 'Prefer Aᵀ for matrix transpose',
    'matrix-of-stack': 'Prefer nested stacks for Matrix.of with two Fin indices',
    'matrix-veccons-vstack': 'Prefer Matrix.vstack for prepending a matrix row',
    'matrix-mulvec': 'Prefer A *ᵥ b for matrix-vector multiplication',
    'dot-product': 'Prefer b ⬝ᵥ x for dot products',
    // not an AGENTS.md rule (user request): explicit `getElem a i h` → `a[i]'h`
    'getelem-explicit-app': null,
    // not an AGENTS.md rule (user request via Tensor): `if decide p then a else b` → `if p then a else b`
    'if-decide': null,
    // not an AGENTS.md rule (user request): `intro _ _ … _` → `intros`
    'tactic-intro-underscores': null,
    // not an AGENTS.md rule (user request): avoid disabling `linter.unusedTactic` via `set_option`
    'unused-tactic-option': null,
    // not an AGENTS.md rule (user request): explicit `Matrix (Fin m) (Fin n) α` → `α ^ (m × n)`
    'matrix-shape-notation': null,
    // not an AGENTS.md rule (user request): matrix entry binders use canonical row/column names `i`, `j`
    'matrix-binder-name': null,
    // not an AGENTS.md rule (user request): `Fin.append a b` → `a ++ b` (`instHAppendFinFun`)
    'fin-append-infix': null,
    'unicode-type-notation': 'ℝ≥0 / ℝ≥0∞ / ℚ≥0 / ℕ+ are not allowed; write NNReal / ℝ₊ / NNRat / ℕ⁺',
};

/** rules switched off by default (too noisy on the corpus; see the calibration notes in the README) */
export const DISABLED = new Set([
]);

const ymd = (d) => `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;

const DATE_RULES = ['date-created-missing', 'date-created-changed', 'date-updated-same',
    'date-updated-stale', 'date-updated-backward', 'date-order', 'date-spacing'];
const STEPS = [
    [headerSpacing, 'header-spacing'],
    [openHeader, 'open-header'],
    [attributeHeader, 'attribute-header'],
    [openSection, 'open-section'],
    [openDuplicate, 'open-duplicate'],
    [openMerge, 'open-merge'],
    [openPrefix, 'open-prefix'],
    [openHiding, 'open-hiding'],
    [openDottedSelection, 'open-dotted-selection'],
    [declKeywordDirText, 'decl-keyword-dir'],
    [declKeywordLemmaText, 'decl-keyword-lemma'],
    [pathPrivate, 'path-private'],
    [attrDocstring, 'attr-docstring', 'attr-docstring-prose', 'attr-docstring-spacing'],
    [dates, ...DATE_RULES],
    [blankSublemmas, 'blank-sublemmas'],
    [lemmaNamespace, 'lemma-namespace', 'lemma-public-alias'],
    [lemmaMainName, 'lemma-main-name'],
    [unicodeTypeNotation, 'unicode-type-notation'],
    [signatureRules, 'section-given', 'section-given-empty', 'section-imply', 'section-proof',
        'assign-by-proof', 'binder-nezero-fuse', 'binder-nat-pos', 'binder-explicit-fact', 'binder-order', 'binder-dep-inst', 'binder-grouping',
        'binder-auto-bound', 'binder-math-name', 'default-arg-given', 'explicit-above-given', 'inst-under-given',
        'implicit-under-given', 'given-inst', 'prop-default-arg', 'given-implicit-dep',
        'given-prop-consecutive', 'given-hyp-index', 'redundant-set-ascription', 'binder-combine',
        'given-unused', 'inst-unused', 'imply-semicolon', 'imply-unused'],
    [indentRules, 'indent-odd', 'indent-deep'],
    // term-mode-exact also suppresses overlapping hints from these proof rules.
    [proofRules, 'proof-binop-newline', 'proof-blank-line', 'paren-by-multiline', 'paren-by-semicolon',
        'tactic-rcases', 'tactic-by-cases', 'tactic-haveI', 'tactic-letI', 'by-calc', 'calc-in-brackets',
        'calc-start-underscore', 'calc-underscore-align', 'calc-underscore-rhs', 'from-by',
        'by-exact', 'term-mode-exact', 'bullet-newline', 'have-inline-once', 'have-underscore',
        'hole-question', 'rw-exact', 'show-multiline', 'joint-random-symbol'],
    [underscoreNameRule, 'binder-underscore-name'],
    [attrRules, 'attr-mp', 'attr-comm'],
];

/**
 * @param {string} source
 * @param {{
 *   file?: string,          // repo-relative path, used in messages (`Lemma/…/X.lean`)
 *   filePath?: string,      // absolute source path used as the AST cache key
 *   root?: string,          // repo root: enables `attr-mp` / `attr-comm` (reads the cited lemma files)
 *   sections?: Iterable<string>,
 *   today?: string,         // YYYY-MM-DD (default: local date)
 *   contentChanged?: boolean|null, // real non-footer diff vs HEAD; null means no Git baseline
 *   rules?: Iterable<string>, // only these rule ids
 *   ast?: boolean,          // false: skip the lean.js AST pass (text-scan fallbacks run instead)
 * }} [opts]
 */
export function lintLean(source, opts = {}) {
    return lint(source, opts);
}

function lint(source, opts, readDateDiff, readHeadSource) {
    const only = opts.rules ? new Set(opts.rules) : null;
    const ruleEnabled = (rule) => only ? only.has(rule) : !DISABLED.has(rule);
    const runAstRules = opts.ast !== false && [...AST_RULES].some(ruleEnabled);
    const steps = STEPS.filter(([, ...rules]) => rules.some(ruleEnabled));
    if (!steps.length && !runAstRules) return [];
    const P = prepare(source);
    const warnings = [];
    let sections, decls, scan;
    const ctx = {
        source: String(source ?? ''),
        P,
        file: opts.file,
        root: opts.root,
        today: opts.today ?? ymd(new Date()),
        contentChanged: opts.contentChanged,
        readDateDiff,
        readHeadSource,
        ruleEnabled,
        isLemmaFile: opts.file ? /(^|\/)Lemma\//.test(opts.file.replace(/\\/g, '/')) : true,
        get sections() { return sections ??= new Set(opts.sections ?? listLemmaTopLevelDirs()); },
        get decls() { return decls ??= findDecls(P); },
        get scan() { return scan ??= scanImportsAndOpens(P); },
        astCovered: new Set(),
        astCursor: 0,
        warnings,
        /** AST rules: quote the statement (`stmt`), find its line in the source when possible */
        warnAst(rule, node, msg, maxLines = 2, follow = null, extra = null) {
            const stmt = quote(node, 120, maxLines);
            // another node with the same text as the previous finding: it is further down
            const last = ctx.astLast;
            const from = last && last.node !== node && last.stmt === stmt && last.line != null ? last.line : ctx.astCursor;
            // `compile` stamps every node with its 1-based source line; text search is only
            // the fallback for a synthetic quote (`quoteAs`) that has no source node.
            // `paren-redundant-arith` keeps the text search: its pretty-printed `stmt` can
            // differ from the source, and a reprint that cannot be found is not a safe fix.
            // When the AST line contains the exact fix text, trust it so an identical
            // expression elsewhere on a later/earlier line cannot steal the warning.
            const exactNodeLine = rule === 'paren-redundant-arith' && node.line != null &&
                extra?.fix?.text && squash(P.raw[node.line - 1] ?? '').includes(squash(extra.fix.text));
            const line = rule === 'paren-redundant-arith'
                ? (exactNodeLine ? node.line : locate(P.raw, stmt, from, follow ? quote(follow, 120, 1) : null))
                : node.line ?? locate(P.raw, stmt, from, follow ? quote(follow, 120, 1) : null);
            // A reprint that cannot be found in the source is not a safe drop suggestion.
            // `paren-redundant-arith` previously warned on pretty-printed `((∑ …) - (∑ …))`
            // with no line, while the source needed those grouping parens inside `|… + …|`.
            if (line == null && rule === 'paren-redundant-arith') return;
            if (line != null) ctx.astCursor = line - 1;
            ctx.astLast = { node, stmt, line };
            ctx.warn(rule, line, null, msg, { stmt, ...(extra ?? {}) });
        },
        warn(rule, line, col, msg, extra = {}) {
            if (!ruleEnabled(rule)) return;
            const quote = RULES[rule];
            warnings.push({
                type: 'warning',
                rule,
                line,
                ...(col != null ? { col } : {}),
                code: line != null ? P.raw[line - 1] ?? '' : extra.stmt ?? '',
                info: `[${rule}] ${msg}${quote ? ` (AGENTS.md: "${quote}")` : ''}`,
                ...extra,
            });
        },
    };
    // AST pass (lean.js); on a parse failure only the text rules run. The same
    // tree is shared by the date rule and every AST rule; parseAst also caches
    // by file path and invalidates when that path's source changes.
    // Signature and proof rules read binder groups, the conclusion colon, and `:=`.
    // Build the tree for them too, so `parseSignature` can reuse it instead of
    // scanning every character of the declaration.
    const wantSigAst = steps.some(([fn]) => fn === signatureRules || fn === proofRules);
    const wantAttributeHeader = ruleEnabled('attribute-header') || ruleEnabled('open-header');
    const tree = opts.ast !== false && (runAstRules || wantSigAst || wantAttributeHeader || DATE_RULES.some(ruleEnabled))
        ? parseAst(source, opts.filePath ?? null)
        : null;
    if (tree) {
        P.tree = tree;
        // Lift trailing `-- created on` / `-- updated on` outsiders out of
        // nested proof statements once per cached tree, before inspecting
        // their parsed positions.
        if (!tree.__lintDatesRelocated) {
            tree.relocate_last_comment?.();
            Object.defineProperty(tree, '__lintDatesRelocated', { value: true });
        }
        ctx.tree = tree;
        for (const r of AST_RULES) ctx.astCovered.add(r);
    }
    for (const [step] of steps) {
        try {
            step(ctx);
        } catch (e) {
            console.warn(`[lemmaLint] ${step.name}: ${e?.message || e}`);
        }
    }
    if (tree && runAstRules) {
        try {
            astRules(ctx, tree);
        } catch (e) {
            console.warn(`[lemmaLint] astRules: ${e?.message || e}`);
        }
    }
    // The AST walk counted lemma/theorem nodes. A mismatch means the tree is not
    // trusted, so the text scan reports `theorem` in `Lemma/` instead.
    if (ctx.declKeywordDirFallback) {
        ctx.astCovered.delete('decl-keyword-dir');
        try {
            declKeywordDirText(ctx);
        } catch (e) {
            console.warn(`[lemmaLint] declKeywordDirText: ${e?.message || e}`);
        }
    }
    // `term-mode-exact` takes precedence inside a single-`exact` proof: the hints to write `apply` (with holes) instead of
    // `exact` (`have-inline-once`, `hole-question` in an `exact`) and a `by-exact` at the same `by` are dropped there
    const tm = ctx.termModeExact ?? [];
    const superseded = (w) => w.line != null && tm.some((r) => w.line - 1 >= r.from && w.line - 1 <= r.to && (
        w.rule === 'have-inline-once' ||
        (w.rule === 'hole-question' && /^exact/.test(w.hole ?? '')) ||
        (w.rule === 'by-exact' && w.line - 1 === r.byLine && w.col === r.byCol + 1)));
    if (tm.length) warnings.splice(0, warnings.length, ...warnings.filter((w) => !superseded(w)));

    // unused `-- given` should be dropped, unused named instImplicit should be `[T]`,
    // and unused named `let` / `have` in `-- imply` should drop the name, not merely be renamed to `_`
    {
        const dropLines = new Set(warnings.filter((w) => w.rule === 'given-unused' || w.rule === 'inst-unused' || w.rule === 'imply-unused').map((w) => w.line));
        if (dropLines.size) {
            for (let i = warnings.length - 1; i >= 0; i--) {
                if (warnings[i].rule === 'binder-underscore-name' && dropLines.has(warnings[i].line))
                    warnings.splice(i, 1);
            }
        }
    }

    warnings.sort((a, b) => (a.line ?? Infinity) - (b.line ?? Infinity) || (a.col ?? 0) - (b.col ?? 0));
    return warnings;
}



/**
 * Lint a file on disk the way the compiler does (repo root derived from the `Lemma/` component of the path).
 * @param {string} source
 * @param {string} leanAbsPath
 */
export async function lintLeanFile(source, leanAbsPath, opts = {}) {
    const norm = String(leanAbsPath).replace(/\\/g, '/');
    const k = norm.lastIndexOf('/Lemma/');
    const root = k >= 0 ? norm.slice(0, k) : undefined;
    const file = k >= 0 ? norm.slice(k + 1) : path.basename(norm);
    return lint(source, { ...opts, file, filePath: path.resolve(leanAbsPath), root },
        root ? () => readDateDiff(root, file) : undefined,
        root ? () => gitOutput(root, ['show', `HEAD:${file}`]) : undefined);
}

function gitOutput(root, args) {
    const result = spawnSync('git', args, { cwd: root, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
    return result.status === 0 ? result.stdout : null;
}

function readDateDiff(root, file) {
    // Compare staged and unstaged edits against HEAD. Footer changes alone
    // do not count as lemma modifications.
    const patch = gitOutput(root, [
        '--literal-pathspecs', 'diff', 'HEAD', '--unified=0', '--no-color', '--no-ext-diff', '--no-textconv', '--', file,
    ]);
    if (patch === null) return null;

    const dateChange = /^[+-]\s*--\s*(created|updated)\s+on\s+\d{4}-\d{2}-\d{2}\s*$/;
    let contentChanged = false;
    let createdDateRemoved = false;
    let updatedDateTouched = false;
    let inHunk = false;
    for (const line of patch.split('\n')) {
        if (line.startsWith('@@ ')) inHunk = true;
        if (!inHunk || (line[0] !== '+' && line[0] !== '-')) continue;
        const date = dateChange.exec(line);
        if (!date) contentChanged = true;
        else if (date[1] === 'updated') updatedDateTouched = true;
        else if (line[0] === '-') createdDateRemoved = true;
    }
    return { contentChanged, createdDateRemoved, updatedDateTouched };
}

/** Whitespace-free text. */
const squash = (s) => String(s ?? '').replace(/\s+/g, '');

/** Index of the `)` matching the `(` at `open`, or -1. */
function matchParen(s, open) {
    let depth = 0;
    for (let i = open; i < s.length; i++) {
        if (s[i] === '(') depth++;
        else if (s[i] === ')' && --depth === 0) return i;
    }
    return -1;
}

/**
 * `((e) : T)` → `(e : T)`: drop the inner paren pair of an ascription, repeatedly for
 * `(((e)) : T)`. Returns null when the text is not of that shape.
 * With `mode: 'outer'`, the span is itself one parenthesized operand (`(e)` / `((e))`) and the
 * outermost pair is dropped instead.
 */
function dropInnerParens(span, mode = 'inner') {
    if (mode === 'sqrt-argument') {
        const open = /^\(\s*√\s*\(/.exec(span)?.[0].length - 1;
        if (!(open >= 0)) return null;
        const close = matchParen(span, open);
        if (close < 0 || !/^\s*\)/.test(span.slice(close + 1))) return null;
        return span.slice(0, open) + span.slice(open + 1, close) + span.slice(close + 1);
    }
    if (mode === 'outer') {
        if (!span.startsWith('(') || matchParen(span, 0) !== span.length - 1) return null;
        return span.slice(1, -1);
    }
    let out = span;
    while (out.startsWith('((')) {
        const close = matchParen(out, 1);
        if (close < 0) return null;
        // the inner group must be the ascription's value: `((… ) : T)`
        if (!/^\s*:/.test(out.slice(close + 1))) return null;
        out = out.slice(0, 1) + out.slice(2, close) + out.slice(close + 1);
    }
    return out === span ? null : out;
}

/** Apply one `fix` to its source line: locate `fixText` by whitespace-free match, then drop the parens. */
function fixLine(raw, fixText, mode = 'inner') {
    const want = squash(fixText);
    if (!want) return null;
    let col = '';
    const at = [];
    for (let i = 0; i < raw.length; i++) {
        if (/\s/.test(raw[i])) continue;
        col += raw[i];
        at.push(i);
    }
    const idx = col.indexOf(want);
    let start;
    let end;
    if (idx >= 0) {
        start = at[idx];
        end = at[idx + want.length - 1] + 1;
    } else if (mode === 'outer') {
        // The reprint may add parens the source does not have (`⬝ᵥ (∂[x] F x)`), so the full
        // text does not match; locate the operand by a shorter prefix and take its balanced pair.
        for (const n of [40, 24, 12]) {
            if (n >= want.length) continue;
            const k = col.indexOf(want.slice(0, n));
            if (k < 0 || raw[at[k]] !== '(') continue;
            const close = matchParen(raw, at[k]);
            if (close < 0) continue;
            start = at[k];
            end = close + 1;
            break;
        }
        if (start == null) return null;
    } else return null;
    const fixed = dropInnerParens(raw.slice(start, end), mode);
    if (fixed == null) return null;
    return raw.slice(0, start) + fixed + raw.slice(end);
}

/**
 * Apply the lint rules' auto-fixes in memory (no file writes): re-lint and rewrite until stable.
 * Only warnings that carry `fix.text` (in-line rewrite), `fix.blankLines` (normalize the run of blank
 * lines starting at the warning), or `fix.replace` (replace `count` lines starting at the warning line)
 * and a located line can be fixed; others stay untouched.
 * @returns {{source: string, applied: Array<{rule: string, line: number}>, stable: boolean}}
 */
export function applyLintFixes(source, opts = {}) {
    let text = String(source ?? '');
    const applied = [];
    for (let round = 0; round < 5; round++) {
        const warnings = lintLean(text, {
            ...opts,
            rules: opts.rules ?? ['binder-nezero-fuse', 'header-spacing', 'attr-docstring-spacing', 'paren-redundant-ascription', 'paren-redundant-arith'],
        });
        const lines = text.split('\n');
        const blankOps = new Map(); // blank-run start line → { rule, want } (run rewritten to `want` lines)
        const replaceOps = new Map(); // warning line → { rule, count, lines } (line splice)
        let changed = 0;
        for (const w of warnings) {
            if (!w.fix || w.line == null) continue;
            if (w.fix.replace) {
                replaceOps.set(w.line, {
                    rule: w.rule,
                    count: w.fix.replace.count ?? 1,
                    lines: w.fix.replace.lines ?? [],
                });
                continue;
            }
            if (w.fix.blankLines != null) {
                blankOps.set(w.fix.at ?? w.line, { rule: w.rule, want: w.fix.blankLines });
                continue;
            }
            if (!w.fix.text) continue;
            const fixed = fixLine(lines[w.line - 1] ?? '', w.fix.text, w.fix.mode);
            if (fixed == null || fixed === lines[w.line - 1]) continue;
            lines[w.line - 1] = fixed;
            applied.push({ rule: w.rule, line: w.line });
            changed++;
        }
        const ops = [];
        for (const [line, { rule, want }] of blankOps) {
            const start = line - 1;
            let end = start;
            while (end < lines.length && /^\s*$/.test(lines[end])) end++;
            if (end - start === want) continue;
            ops.push({ start, end, replacement: Array(want).fill(''), rule });
        }
        for (const [line, { rule, count, lines: replacement }] of replaceOps) {
            const start = line - 1;
            if (start < 0 || start >= lines.length) continue;
            const end = Math.min(lines.length, start + Math.max(1, count));
            if (end === start + 1 && replacement.length === 1 && replacement[0] === lines[start]) continue;
            ops.push({ start, end, replacement, rule });
        }
        // from the bottom up, so the earlier line numbers stay valid
        for (const op of ops.sort((a, b) => b.start - a.start)) {
            lines.splice(op.start, op.end - op.start, ...op.replacement);
            applied.push({ rule: op.rule, line: op.start + 1 });
            changed++;
        }
        if (!changed) return { source: text, applied, stable: true };
        text = lines.join('\n');
    }
    return { source: text, applied, stable: false };
}
