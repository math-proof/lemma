# py project workflow

this is designed for `E:\github\py` or `~/github/py` project, ie: you're working under `E:\github\py` or `~/github/py`

## Lemma rename
- Link Python modules to Lean modules by semantic similarity. The formal statements may differ.
- Rename a py lemma using `sh/rename.sh`.
- Don't modify proof code.
- Execute `ps1/run.ps1`, fixing errors if necessary. Do not modify the given, imply, or proof body. The result should be like:

  proved = 4042
  total = 4288
  failed = 0
  plausible = 0

- Every verification report must include `proved = N` (the current count of `axiom.axiom` rows for `user='py'` with `state='proved'`) in addition to total/failed/plausible, for example `proved = 4042 / total = 4288 / failed = 0 / plausible = 0`.

- Open the summary at http://localhost:8080/py/ and check that the unformalized list is empty. If it is not empty, some paths might have been neglected in a rename. If you cannot find it in the rename log, find the most similar lean path for the py lemma; repeat the previous steps.
- `git add .`, commit, and push.

### Debugging a proof failure after a rename

- Compare the renamed file with the original using `git log --follow -p -- <old-path>` and `git show HEAD:<old-path>` (or the last commit that contains the old path). Check whether the proof steps changed and how the old module name expressed its premises.
- A rename can change how `@apply` infers the statement from the module name. If the old proof expected a separate premise at `Eq[0]` but the renamed lemma produces an equivalence there, add `@apply(given=True)` to restore the original implication. Confirm this against the old statement before changing the decorator.
- The cubic-root rename from `Set.Eq.of.In.cubic_root.third` exposed this issue when `Nat.InMul.of.In_Ico.Gt_0.apply(Eq[0], 3)` received an equivalence instead of an interval-membership premise. The explicit decorator restored the premise and the existing proof passed.
- Verify the renamed module with `run.run_with_module`, then rerun `ps1/run.ps1`. If Windows console encoding hides the proof error, set `$env:PYTHONUTF8 = '1'` for the run.

## Unformalized lemma
If an unformalized lemma is detected:
- Find its Lean equivalent and its Lean file path.
- If no real Lean file exists for the exact module path, check whether it is an attribute-generated module path (for example `@[path, comm, mp, mpr]`); use the generated module name, not only the physical `.lean` path.
- `given` and `of` are equivalent spellings in py. `Is`/`is` and `In`/`in` are likewise normalized. Do **not** rename a py module merely to convert between these forms; if it already normalizes to the Lean/generated path, no rename is needed.
- Python module paths cannot contain `'`; remove apostrophes when mapping a Lean name to py (`Rotary'` → `Rotary`, so `Matrix.MulT_Rotary'.eq.Rotary'__Sub` corresponds to `Matrix.MulT_Rotary.eq.Rotary__Sub`). The unformalized checker applies the same apostrophe stripping to Lean modules.
- If the Lean lemma exists but its generated path is missing from `axiom.lemma`, register the generated paths from the **Lean repository** (not the py repository):

  ```bash
  cd ~/github/lean  # or E:\github\lean
  node scripts/docstring.js Lemma/.../File.lean
  ```

  This parses `@[path, comm, mp, mpr]` and the other custom attributes, checks every generated name with `#check`, and inserts missing rows / updates `meta.attributeGenerated` and `meta.path` in `axiom.lemma`. It syncs the database even when it prints `docstring unchanged`; do not skip it merely because the docstring is already current. Use `--dry-run` only when you explicitly want no database write. Afterward, verify the generated modules with:

  ```sql
  select module,
         json_unquote(json_extract(meta, '$.attributeGenerated')) as generated,
         json_unquote(json_extract(meta, '$.path')) as source_path
  from axiom.lemma
  where module in ('Lean.Module.Path', 'Lean.Generated.Module.Path');
  ```

  Then refresh http://localhost:8080/py/ and confirm the lemma leaves the unformalized list. Do not insert generated module rows by hand unless `docstring.js` is unavailable.
- If the generated docstring lists attributes (for example `[And.left]`, `[And.right]`) but every link points to the base path, the docstring is stale. Run `docstring.js` anyway: it regenerates the links (for example `...All_Ne0ProbJoint.fst` / `.snd`) and syncs those generated paths. Lowercase suffixes such as `.fst`, `.snd` and `.weighted` are stripped by the unformalized check, so they also satisfy the parent py module name.
- If the Lean module has no generated paths to register (for example, only `@[path]`) but its physical row is missing from `axiom.lemma`, compile and register that module directly from the Lean repository. On Linux:

  ```bash
  cd ~/github/lean
  env -u LD_LIBRARY_PATH node scripts/run.js -Modules Lean.Module.Path -limit 1
  ```

  `-Modules` limits the run to the named module and skips orphan deletion. Verify that the row now exists before refreshing the summary.
- Only when the normalized py module really differs from the Lean module, rename it with `sh/rename.sh`, then follow the lemma-rename workflow above.
- If `lake build`, `run.js`, or `docstring.js` fails because of a Lean compile error, do not keep retrying or hand-fix Lean files outside the py scope. Notify the responsible Lean scope agent using the inter-agent protocol below.

## Inter-agent protocol for Lean fixes

The Lean repository (`~/github/lean` or `E:\github\lean`) assigns each lemma subtree to the agent named after its folder, for example `Tensor`, `Set`, `Nat`, or `Vector`, through nested `AGENTS.md` files.

- For a single failing file, start at that file’s directory and walk upward to the nearest `AGENTS.md`; its folder name is the assignee.
- For multiple files, determine the assignee for each file and use their common parent folder when coordination is needed (often `Lemma`). If a file is under `Theorem/...`, follow the `AGENTS.md` hierarchy there instead of assuming the corresponding `Lemma/...` owner is responsible.
- Forward enough context for the assignee to work without rediscovering it: the failing command, module names, file paths with line numbers, exact compiler diagnostics, dependent modules, and the generated row or py lemma that is blocked.
- Do not directly edit another Lean agent’s scope from py. Running the Lean repository’s documented scripts (`docstring.js`, `run.js`, and similar) is allowed, but manual proof fixes belong to the scope owner.

### Instruction (`py` → `$Assignee`)

Write a self-contained prompt in a copyable fenced block:

```text
To: $Assignee; From: py.

## Goal
Describe the Lean compile failure and the final result needed, including the
blocked py lemma / generated module and the command that must succeed.

## Report requested
List the information py needs to continue: changed files, remaining failures,
rebuild status, generated-row sync status, and any cross-scope blockers.
```

### Conversation and report

When further coordination is needed, keep the same `To:` / `From:` header and append a `## Report requested` section. The assignee’s report should also be copyable:

```text
To: py; From: $Assignee.

## Report delivered
Report the root cause, changed files, exact modules rebuilt, remaining errors,
and whether the blocked `docstring.js` / `run.js` step now succeeds.
```

## sync created date
run /mnt/e/github/py/util/sync_created_dates.py in linux, not in windows to synchronize the data created.

The straightforward `python3 util/sync_created_dates.py` run resolves `PY_ROOT` through the `/home/cosmos/github/py → /mnt/e/github/py` symlink, so its `ROOT` became the stale Windows clone `/mnt/e/github/lean` (0 updates there). Re-run it with `ROOT` pointed at the real Linux checkout `/home/cosmos/github/lean`, for example:

```bash
python3 - <<'EOF'
import importlib.util, sys
from pathlib import Path
spec = importlib.util.spec_from_file_location('scd', '/mnt/e/github/py/util/sync_created_dates.py')
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
m.PY_ROOT = Path('/mnt/e/github/py')
m.ROOT = Path('/home/cosmos/github/lean')
m.LEMMA_DIR = m.ROOT / 'Lemma'
sys.argv = ['sync_created_dates.py']  # add '--dry-run' first
m.main()
EOF
```

Check the summary line afterwards (`would-update=0` after a real run), and confirm the target Lean file's `-- created on` matches the py `# created on`.

## git push network routes
The origin is `https://github.com/math-proof/lemma.git`. If push fails with `Connection was reset`, `Could not resolve host`, proxy errors, or similar network failures, try both channels before reporting a blocker:

1. **Direct connection** — clear proxy environment variables and disable Git proxy config for this command:

   ```bash
   env -u http_proxy -u https_proxy -u all_proxy \
       -u HTTP_PROXY -u HTTPS_PROXY -u ALL_PROXY \
       git.exe -c http.proxy= -c https.proxy= \
       -C 'E:/github/py' push origin master
   ```

   From Linux against `~/github/py`, use `git -C ~/github/py ...` instead of `git.exe -C 'E:/github/py'`.

2. **Local proxy** — if the direct route still fails and the proxy is listening, push through `http://127.0.0.1:7897`:

   ```bash
   git.exe -C 'E:/github/py' \
       -c http.proxy=http://127.0.0.1:7897 \
       -c https.proxy=http://127.0.0.1:7897 \
       push origin master
   ```

Do not change the remote URL or commit merely to work around the network issue. If both routes fail, report the commit hash and exact error and ask whether to leave the commit local.
