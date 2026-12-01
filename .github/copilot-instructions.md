## Quick orientation

This repo is a Lean 4 / mathlib-derived project that builds a large theorem library (under `Lemma/`) and a Node website that visualizes Lean code with KaTeX. Key tools: `lean` / `elan`, `lake` (build tool), and standard shell scripts under `sh/`.

Keep changes small and local: many files are interdependent (imports are computed from file paths). Use the project's scripts to recompute imports and update downstream artifacts.

## Essential commands
- Build the Lean project (Linux/macOS):
  - `lake build`
- Recompute import/test SQL and push lemma metadata into MySQL (requires env vars `MYSQL_PWD`):
  - `node scripts/run.mjs`
- Update pinned package dependencies (mathlib and other packages):
  - `bash sh/update.sh`
- Quick local check used by CI locally:
  - `lake setup-file test.lean`

## Files and directories you will use most
- `Lemma/` — the Lean library. Most PRs change files here. Many subdirs (e.g. `Lemma/Bool/`, `Lemma/Int/`, `Lemma/Tensor/`).
- `*.lean` vs `*.echo.lean` — the scripts and `scripts/run.mjs` intentionally skip `*.echo.lean` files. Prefer editing plain `.lean` files.
- `lake-manifest.json`, `lakefile.toml`, `.lake/` — lake packages are pinned here (mathlib, aesop, Qq, etc.). Use `lake` commands to change/update.
- `server/json/` — precomputed indices like `mathlib.jsonl`, `mathlib.tsv`, and other JSON used by the website. If you change export formats, update these.
- `server/`, `website/`, and `static/` — the Node server, docs site, and static assets. Search pages and KaTeX rendering read Lean-sourced data.
- `sh/` — repository maintenance scripts (`update.sh`, `utility.sh`). Read them before automating changes.

## Naming and code conventions (explicit project rules)
- CamelCase is used for unary functions/lemmas (examples: `LogSumExp` in `README.md`).
- Snake_Case is used for binary functions: `Eq_Log`, `DivOneTwo` avoided by apostrophe rules.
- Apostrophe separates consecutive digits: `Div1'2` means `1 / 2`.
- Infix operators map to capitalized predicates (examples in `README.md`): `X.eq.Y` → `EqXY`; `X.gt.Y` → `GtXY`.
- Plural `S` and Identity abbreviations are used heavily (see `README.md` section “Lemma Naming Convention”). Follow existing names when adding new lemmas.

## Project-specific patterns you must respect
- Many build / metadata scripts parse attributes in Lean source (e.g. `@[path, comm]`, `mp`, `mpr`, `mp.comm`, `comm.is`, and `mt` tokens). See `scripts/run.mjs` for examples of how these attributes are interpreted and transformed into alternative module names. If you modify attribute usage, update `scripts/run.mjs` logic accordingly.
- Avoid mass renames of modules without updating import paths — `scripts/run.mjs` and `lake` build rely on module ↔ file path mapping (module = path under `Lemma/` with `.` separators). Use `lake` tooling and `git mv` for renames.

## Integration points & external deps
- mathlib4 and other third-party lean packages are pinned in `lake-manifest.json` (do not change pinned revisions without coordinating updates). Use `sh/update.sh` to incrementally update dependencies.
- The metadata runner uses MySQL (database `axiom`). Set `MYSQL_PWD` and, if needed, `MYSQL_PORT`.
- Frontend visualization depends on static assets in `static/` and the Node routes under `request/`. If you change Lean AST->HTML output, update these components and re-generate any JSON indices in `server/json/`.

## Minimal checklist for common tasks
- Make a small Lean change: edit `Lemma/.../*.lean` → run `lake build` → run `node scripts/run.mjs` to refresh DB/index → smoke test `http://127.0.0.1/lean/` and `website/`.
- Add a new lemma file: ensure path matches module name (e.g. `Lemma/Tensor/NewLemma.lean` → module `Lemma.Tensor.NewLemma`) and follow naming conventions.

## Quick examples
- Rebuild and push lemma metadata to MySQL (Linux):
  - `node scripts/run.mjs` (requires `MYSQL_PWD`)
- Recompute imports only:
  - `lake setup-file test.lean`

## If something breaks
- Check runner output and `.lake/build` for failing module builds or `sorry` warnings.
- If CI pins fail, inspect `lake-manifest.json` and run `sh/update.sh` to update dependencies incrementally.

If any of these areas are unclear or you'd like more examples (renaming modules, attribute handling in `scripts/run.mjs`, or how the website consumes `server/json/` artifacts), tell me which area to expand and I'll iterate.
