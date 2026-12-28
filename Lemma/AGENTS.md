# Lemma
Agents under `Lemma/` inherit this together with the root [root](../AGENTS.md)

## Workflow
scripts to run:
- node scripts/lint.js
  issue style warnings `warning:LINE:COL: [rule-id] … (AGENTS.md: "…")` for the style rules the compiler checks (layout, binder order, sections, tactics, dates, `open`, attribute docstrings). Fix every warning and re-run until none remain; only leave one if it is a false positive, and name its rule id in your summary. Warnings never fail linting.
- node scripts/render.js
  - default lightweight render: writes the MySQL lemma row with imports and given/imply LaTeX, leaves proofs null.
  - run --echo option if requested
    - full Echo render for proof LaTeX/structs and proof fingerprints (also builds the inverted index and latex fingerprint in MySQL for lean2latex searching).
    - edit the algorithm-generated *.echo.lean only for debugging.
- node scripts/prune_import.js
  simplify `import` statements
- node scripts/docstring.js
  prune/verify attribute docstrings for `@[path, ...]` private lemma main
- `node scripts/lemmaPath.js <file.lean>`
  - In every Lemma section, run this command when creating or refactoring a declaration. Use the canonical path it reports for placement. Add `--lemma <name>` to check a specific declaration.
- `node scripts/lemmaMove.js`
  - Move a lemma only when the requested work requires it. Follow the root scope and authorization rules.
  - To preview a whole-module move, run `node scripts/lemmaMove.js --dry-run <file.lean>`.
  - To preview extracting one lemma, run `node scripts/lemmaMove.js --dry-run --lemma <name> <file.lean>`.
  - Check the destination, then rerun the same command without `--dry-run`. Recheck the classification with `lemmaPath.js` at the new location and rebuild the affected modules and callers.
- node scripts/search.js
  search for similar conclusions before adding a lemma to avoid duplicating proofs
- node scripts/delete.js
  maintain inverted-index table while deleting unwanted lemmas, don't delete lemma files manually
- node scripts/blast_radius.js --build
  rebuild the affected callers if assumptions, binders or lemma name is modified.

## Coding rules
- Drop unused `open`s. Keep `open scoped` and any `open` needed for name resolution, notation, or instances.
- In docstring, don't paste lean code or repeat latex blocks already rendered in given/imply/proof part.
- As a heuristic, omit `(v : T)` and `↑` when Lean can infer the type or insert the coercion.
- Tactics convention within the `proof` section:
  - inline `have` without introducing `show` if it is referenced only once
  - delete `classical` when redundant (proof/def still elaborates and builds without it)
  - use `grind`/`aesop` as much as possible
- private lemma without @[path] can be:
  - inlined if it is referenced only once within the file and no extra `have` will be introduced 
  - extracted as a standalone lemma with @[path] abiding by AGENTS.md if it is duplicated in multiple lean files
