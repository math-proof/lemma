# server

The command-line guard in `scripts/buildGuard.js` queues new builds at 16 GiB of shared cgroup usage and resumes only below 14 GiB. Check `tmp/lean-build-guard.log` for queue and resume events. Running builds continue.

- Owns the Node.js toolchain:
  - `app.js` — HTTP server rendering `?lemma=` and `?module=` pages: resolve the namespace → Lean file → `.echo.lean` → Vue payload via `server/lean` → `server/views/lemma.ejs`. PM2 serves it as the `lemma` app (`./scripts/start.sh`).
  - `lean/` — the lean.js parser, `render2vue`, and the lint rules behind `scripts/lint.js` style warnings.
    - `unicode-type-notation`: the disallowed Unicode type notations `ℝ≥0` / `ℝ≥0∞` / `ℚ≥0` / `ℕ+` must be written as `NNReal` / `ENNReal` / `NNRat` / `ℕ⁺`.
  - CLI tools — `lemmaSectionKind.js`, `scanLemmaPaths.js`; the compile + style-warning linter CLI is `scripts/lint.js`.
  - Path classification and path-check CLI — `scripts/lemmaSection.js` / `scripts/lemmaPath.js` — imported by the server search and echo pipeline; AST/echo regression CLI is `scripts/lean/regression.js`.
- Scope: edit only `server/`. Never change Lean sources to make the parser or a rendered page look right; fix the pipeline instead.
- PM2 does not reload JavaScript. After a change to a file the `lemma` process loads, restart with `./scripts/start.sh` before the change is done. An edit that is not restarted is still the previous process. That process is the import graph of `app.js` plus the views it renders (`vscode`, `lemma`, `search`, `package`, `hierarchy`, `mathlib`, `newTheorem`, `markdown`, `mdList`). `http://localhost/lean/vscode` and `http://localhost/lean` are that process.
- `parser/node.js` is also imported by the markdown parser in [client/parser](../client/parser/markdown.js). A change there needs the restart and `npm run build:vue`.
- Formalization pipeline: deploys the site for a lemma whose path was created by the [Lemma](../Lemma/AGENTS.md) agent, with LaTeX rendered by the [client](../client/AGENTS.md) agent.
- Everything else is inherited from the parent [root](../AGENTS.md).
