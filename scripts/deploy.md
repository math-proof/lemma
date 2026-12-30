# Incremental deployment

Run from the checkout on the machine that holds the authoritative source and MySQL data.

| Command | Work selected |
| --- | --- |
| `bash scripts/deploy.sh` | Check all scopes, excluding generated Echo files |
| `bash scripts/deploy.sh --md` | Sync Markdown and papers under `md/` only |
| `bash scripts/deploy.sh --vue` | Build changed Vue inputs, sync client and bundle files |
| `bash scripts/deploy.sh --server` | Sync server, local dependencies and package files, check npm and restart when needed |
| `bash scripts/deploy.sh --lean` | Sync Lean sources and changed search rows by lemma ID |
| `bash scripts/deploy.sh --db` | Compare MySQL tables and refresh changed ones |
| `bash scripts/deploy.sh --ocr` | Sync the OCR worker, INT8 model and runtime manifests |
| `bash scripts/deploy.sh --full` | Force all scopes, rebuild Vue, refresh every table and restart the server |

Combine scopes, for example `--md --vue`. Add `-n` or `--dry-run` to any invocation. Preview uses rsync dry-run and existing bundle files. New bundle names become available after a build. Database previews read local dumps and remote definitions and can create and drop isolated schema probes. They leave live tables and deployment fingerprints unchanged.

Set `REMOTE_MYSQL_USER` and `REMOTE_MYSQL_HOST` for SSH. Database modes additionally need `REMOTE_MYSQL_PWD`, with `REMOTE_MYSQL_PORT` defaulting to 3306. Local MySQL uses `MYSQL_HOST`, `MYSQL_PORT`, `LOCAL_MYSQL_USER` and `MYSQL_PWD`. Use SSH keys and keep secrets outside the source tree. The destination is `~/github/lean`. Production restarts set `LEAN_TERMINAL=disabled`. Local development is unaffected.

## Incremental Lean sync

Preview with `bash scripts/deploy.sh --lean -n` and apply with `bash scripts/deploy.sh --lean`. The planner hashes Git-listed sources, including untracked nonignored files. It skips `*.echo.lean` and leaves existing remote Echo files alone. Render changed lemmas locally before deployment. The server has no Lean toolchain.

Each run compares per-ID row counts and aggregated SHA-256 digests for `lemma`, `docstring`, `fingerprint` and `inverted`. This scans both databases so re-renders are visible even with a clean Git status. Only differing ID groups in each table are transferred or deleted. A single transaction verifies the changed groups before commit. The file transfer is separate. Rerun after concurrent edits or an interrupted deployment.

Use `--db` for schema changes, large replacements, `mathlib` and `unicode`. Combining `--lean` with `--db` or running the default deployment uses the broader table staging workflow.

## CPU OCR

The single `lemma-node` process starts an OCR worker thread on the first image request. It reuses the INT8 ONNX sessions. No standalone OCR service or listening port is needed.

Stage a trusted exported release with `bash scripts/stageOcr.sh /path/to/release` (default `tmp/ocr-release`). The nine files in `scripts/ocrRuntime.txt` go under Git-ignored `assets/ocr/`. Keep the model, tokenizer, prompt and package lock from the same release. Never copy local node_modules to production.

Preview with `bash scripts/deploy.sh --ocr -n`, then apply with `bash scripts/deploy.sh --ocr`. The scope includes `server/ocr.js` and `server/ocrWorker.js`. The main app must already register the OCR route. Combine with `--server` for app changes. Automatic deployments include staged assets. A full deployment rechecks checksums. Changes trigger a native dependency check in the model directory, set `OCR_MODEL_DIR` in the app environment and restart lemma-node once. An unchanged incremental run skips these actions. Startup alone does not run inference. Verify by pasting a sample image on the search page.

## State and recovery

State lives under `$XDG_STATE_HOME/lemma-deploy` or `~/.local/state/lemma-deploy`, keyed by SSH destination and options, with a separate database directory per port. Run deployments from one machine at a time. A local lock serializes runs for a destination. File hashes cover tracked and nonignored new working-tree files in managed paths, plus generated Vue files. Symlinks, hidden files and common credentials are excluded. Review new files before deploying. Only previously managed paths are deletion candidates. A failed transfer leaves a pending list for the next run.

Vue and server action fingerprints are independent. The planner follows literal relative JS imports across trees. Include dynamically resolved dependencies explicitly in the planner when adding them. A shared file uploaded in one mode can still trigger a build or restart in the other. Production npm checks package hashes before installing.

Database checks stream each primary-key-ordered local dump once into a private compressed snapshot. Allow temporary space for changed tables. SHA-256 hashes of the INSERT stream, canonical SQL file and normalized live schema determine which tables need work. Changed tables are validated together before one atomic rename. Changed schemas retain the previous table as `<table>_backup_<UTC timestamp>_<run id>`. Review backups separately. Unchanged schemas retain no extra backup after a successful data refresh.

This compares local data to the last successful upload. Out-of-band remote row or file edits require `--full` to reconcile. Full mode still respects managed paths and schema safeguards. A database swap and service restart are separate steps. Retry after failures.

Run local tests with `node --test --test-concurrency=1 scripts/deploy.test.js scripts/deployMysql.test.js`.
