# scripts

Agent scope: `scripts/` (agent name `scripts`). Inherits the root [`AGENTS.md`](../AGENTS.md).

This folder owns the algorithmic tools. A script may rewrite files outside `scripts/` when it is run as a tool. Hand-edits outside `scripts/` are not allowed: Lean sources, the parser, and the site belong to the agent that owns that folder. Fix the tool here, then run it.

## Style lint

`node scripts/lint.js [--fix | --no-compile] <file-or-module>` checks the mechanically enforced style rules and prints `warning:LINE:COL: [rule-id] …`. Warnings do not fail the process and are not stored on the lemma row.

- `--no-compile` skips compilation. Use it when only the style warnings matter.
- `--fix` rewrites the fixable rules in place and stops before compiling. Fixable today: `attr-docstring-spacing`, `binder-nezero-fuse`, `header-spacing`, `matrix-transpose`, `paren-redundant-ascription`, `paren-redundant-arith`, `prefer-max-dot`, `prefer-sum-dot`. `binder-nezero-fuse`, `matrix-transpose` (the `Matrix.transpose f` → `fᵀ` substitution), `prefer-max-dot` (`Function.max f` → `f.max`) and `prefer-sum-dot` carry no local parse proof, so they are reported as skipped and rewritten only when the rule is named explicitly (`applyLintFixes(source, { rules: [...] })`).
- Tests: `node --test scripts/lint/*.test.js`.

Lint requires the lean.js AST before running any checks. If parsing fails or lint detects a broken AST, stop and report the reproducer to @parser. Keep layout checks on the original source for columns and whitespace.

Rules that read the declaration node instead of scanning the proof character by character:

- `parseSignature` takes binder groups, the conclusion colon, and `:=` from the lemma node. Bracket text still comes from the pairs `prepare` already built.
- Binder rules that consume that signature: `binder-order`, `binder-dep-inst`, `binder-grouping`, `binder-combine`, `binder-nezero-fuse`, `binder-auto-bound`, `default-arg-given`, `explicit-above-given`, `inst-under-given`, `implicit-under-given`, `given-inst`, `prop-default-arg`, `given-hyp-index`, `redundant-set-ascription`. `given-unused`, `inst-unused`, and `imply-unused` take the binder list from the node; “is this name used later?” is still a text scan.
- `binder-combine` folds two binders of the same kind and type. They do not have to be adjacent: `{n d_z : ℕ}` / `{m : Z}` / `{l : ℕ}` becomes `{n d_z l : ℕ}` and `{m : Z}`, unless a binder in between depends on the moved names or the moved binder depends on it.
- Tactic shape read from the tree: `tactic-rcases`, `tactic-by-cases`, `by-calc`, `calc-in-brackets`, `from-by`, `by-exact`, `term-mode-exact`, `joint-random-symbol`, `tactic-intro-underscores` (AST-only). `let-fun-binder` rewrites `let x : A → B := fun a => e` to `let x (a : A) : B := e`.
- Still text-only, because the tree does not keep the spelling or the columns: `rw-exact`, `hole-question` (`?name` / `?_`), `unicode-type-notation` (`ℝ≥0` / `ℝ≥0∞` / `ℚ≥0` / `ℕ+`), and the `calc` alignment rules.

The rule catalog is `scripts/lint/README.md`.

## Other tools

- `node scripts/lemmaPath.js` — section, imply, and given path for a statement. `node scripts/lemmaMove.js` renames the module when a path change is demanded.
- `node scripts/render.js [--echo]` — default writes the MySQL row for the import graph and given/imply LaTeX with proofs left null; `--echo` also writes `.echo.lean`, proof LaTeX/structs, and proof fingerprints.
- `node scripts/delete.js` — remove a lemma and update that index. Do not delete lemma files by hand.
- `node scripts/prune_import.js` — shorten imports. `node scripts/docstring.js` — attribute docstrings on `@[path, …] private lemma main`.
- `node scripts/search.js` — similar conclusions, so a new lemma does not duplicate a proof.
- `node scripts/defMove.js` — move a declaration. `node scripts/regression.js` and `node scripts/lean/regression.js` — JSON / hole-regex and AST / echo regression.
- `scripts/sql/` is the MySQL schema (`create/`, `insert/`, `select/`). `scripts/deploy.sh` applies `scripts/sql/create/*.sql`. Per-section dumps `scripts/sql/test*` stay local.
- Offline modules that neither page loads live here too: `scripts/lean/cliInput.js`, `fingerprintPattern.js`, `lemmaFullTextSearch.js`, `parseLeanStub.js`, `readingHtml.js`, `sectionOpenWarnings.js`, and `scripts/parser/lean.open-in.regression.js`.
- `node scripts/uncIoCheck.js` — the one-command UNC read/write test: runs the WSL-side round trip (read `AGENTS.md`, scratch file `hello` → `world` → read back → delete) and prints the UNC paths a Windows agent pastes into its own Read/Edit tools.
- `*.test.js` under `scripts/` is the local test suite (gitignored). `node scripts/parser/lean/vecCons.latex.test.js` is one file; `node --test "scripts/parser/**/*.test.js"` runs that tree (a bare directory argument is not discovered on this Node).

For style-only questions, skip `lake build` and `lake env lean`.
