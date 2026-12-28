# Theorem

## Workflow
scripts to run:
- node scripts/lint.js
  Compile the theorem and report Lean errors and style warnings `warning:LINE:COL: [rule-id] … (AGENTS.md: "…")` for the style rules the compiler checks (layout, binder order, sections, tactics, dates, `open`, attribute docstrings). Fix every warning and re-run until none remain; only leave one if it is a false positive, and name its rule id in your summary. Warnings never fail linting.
- node scripts/prune_import.js
  simplify `import` statements
- Whenever you create or refactor a theorem declaration, run `node scripts/defPath.js <file.lean>` and use the canonical path it reports for placement.
- If the requested work requires relocating a theorem, follow the existing scope and authorization rules. Always specify the theorem with `--def`.
  1. Preview the move with `node scripts/defMove.js --def <qualified-name> --dry-run <file.lean>`.
  2. Review the preview, then run `node scripts/defMove.js --def <qualified-name> <file.lean>`.
  3. Rerun `node scripts/defPath.js <destination.lean>` to confirm the classification and canonical path. Rebuild the affected modules and their callers.

## Coding rules
- Drop unused `open`s. Keep `open scoped` and any `open` needed for name resolution, notation, or instances.
- Don't paste lean code in docstring
- Rebuild the affected callers if assumptions, binders or lemma name is modified.
- As a heuristic, omit `(v : T)` and `↑` when Lean can infer the type or insert the coercion.
- Tactics convention within the `proof` section:
  - inline `have` without introducing `show` if it is referenced only once
  - delete `classical` when redundant (proof/def still elaborates and builds without it)
  - use `grind`/`aesop` as much as possible
  - Prefer `√` (Root.sqrt notation) over `Real.sqrt` at call sites when both mean the same thing.