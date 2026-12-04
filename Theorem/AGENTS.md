# Theorem

## Workflow
scripts to run:
- lake build <Module.Name> / lake env lean <path/to/file.lean>
  compile the lemma and report Lean errors
- node scripts/lint.js
  Compile the theorem and report Lean errors and style warnings `warning:LINE:COL: [rule-id] … (AGENTS.md: "…")` for the style rules the compiler checks (layout, binder order, sections, tactics, dates, `open`, attribute docstrings). Fix every warning and re-run until none remain; only leave one if it is a false positive, and name its rule id in your summary. Warnings never fail linting.
- node scripts/prune_import.js
  simplify `import` statements
- node scripts/defPath.js
  suggest a theorem path and use `node scripts/defMove.js` to move the theorem module when requested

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