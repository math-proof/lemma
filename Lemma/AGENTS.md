# Lemma
Agents under `Lemma/` inherit this together with the root [root](../AGENTS.md)

## Workflow
scripts to run:
- lake build <Module.Name> / lake env lean <path/to/file.lean>
  compile the lemma and report Lean errors
- node scripts/lint.js
  issue style warnings `warning:LINE:COL: [rule-id] … (AGENTS.md: "…")` for the style rules the compiler checks (layout, binder order, sections, tactics, dates, `open`, attribute docstrings). Fix every warning and re-run until none remain; only leave one if it is a false positive, and name its rule id in your summary. Warnings never fail linting.
- node scripts/render.js
  - default lightweight render: writes the MySQL lemma row with imports and given/imply LaTeX, leaves proofs null.
  - with --echo option
    - full Echo render for proof LaTeX/structs and proof fingerprints (also builds the inverted index and latex fingerprint in MySQL for lean2latex searching).
    - edit the algorithm-generated *.echo.lean only for debugging.
- node scripts/prune_import.js
  simplify `import` statements
- node scripts/docstring.js
  prune/verify attribute docstrings for `@[path, ...]` private lemma main
- node scripts/lemmaPath.js
  - suggest a better lemma path if it isn't consistent
  - use `node scripts/lemmaMove.js` to rename the Lean lemma module if demanded
- node scripts/search.js
  search for similar conclusions before adding a lemma to avoid duplicating proofs
- node scripts/delete.js
  this script maintains inverted-index table while deleting unwanted lemmas, don't delete lemma files manually

## Coding rules
- Drop unused `open`s. Keep `open scoped` and any `open` needed for name resolution, notation, or instances.
- In docstring, don't paste lean code or repeat latex blocks already rendered in given/imply/proof part.
- Rebuild the affected callers if assumptions, binders or lemma name is modified.
- As a heuristic, omit `(v : T)` and `↑` when Lean can infer the type or insert the coercion.
- Tactics convention within the `proof` section:
  - inline `have` without introducing `show` if it is referenced only once
  - A sub lemma without @[path], referenced only once, can be inlined if no extra `have` is introduced
  - delete `classical` when redundant (proof/def still elaborates and builds without it)
  - use `grind`/`aesop` as much as possible