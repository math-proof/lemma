# py project workflow

this is designed for `E:\github\py` or `~/github/py` project, ie: you're working under `E:\github\py` or `~/github/py`

## Lemma rename
- Rename a py lemma using `sh/rename.sh`.
- Execute `ps1/run.ps1`, fixing errors if necessary. Do not modify the given, imply, or proof body. The result should be like:

  proved = 4043
  total = 4291
  failed = 0
  plausible = 0

- Open the summary at http://localhost:8080/py/ and check that the unformalized list is empty. If it is not empty, some paths might have been neglected in a rename. If you cannot find it in the rename log, find the most similar lean path for the py lemma; repeat the previous steps.
- `git add .`, commit, and push.

## Unformalized lemma
If an unformalized lemma is detected:
- Find its Lean equivalent and its Lean file path.
- If no real Lean file exists for the exact module path, check whether it is an attribute-generated module path (for example `@[path, comm, mp, mpr]`); use the generated module name, not only the physical `.lean` path.
- `given` and `of` are equivalent spellings in py. `Is`/`is` and `In`/`in` are likewise normalized. Do **not** rename a py module merely to convert between these forms; if it already normalizes to the Lean/generated path, no rename is needed.
- If the generated path is missing from `axiom.lemma`, sync it with the Lean repository's `node scripts/docstring.js <Lemma/.../File.lean>` rather than renaming the py lemma.
- Only when the normalized py module really differs from the Lean module, rename it with `sh/rename.sh`, then follow the lemma-rename workflow above.

## sync created date
run /mnt/e/github/py/util/sync_created_dates.py in linux, not in windows to synchronize the data created.
