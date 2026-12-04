# mjs

- Owns the Node.js toolchain:
  - `app.js` — HTTP server rendering `?lemma=` / `?theorem=` pages: resolve module or theorem path → Lean file → `.echo.lean` → Vue payload via `server/lean` → `server/views/lemma.ejs`; run with `npm start`.
  - `lean/` — the lean.js parser, `render2vue`, and the lint rules behind `scripts/lint.js` style warnings.
    - `unicode-type-notation`: the disallowed Unicode type notations `ℝ≥0` / `ℝ≥0∞` / `ℚ≥0` / `ℕ+` must be written as `NNReal` / `ENNReal` / `NNRat` / `ℕ⁺`.
  - CLI tools — `lemmaSectionKind.js`, `scanLemmaPaths.js`; the compile + style-warning linter CLI is `scripts/lint.js`.
  - Path classification and path-check CLI — `scripts/lemmaSection.js` / `scripts/lemmaPath.js` — imported by the server search and echo pipeline; AST/echo regression CLI is `scripts/lean/regression.js`.
- Scope: edit only `server/`. Never change Lean sources to make the parser or a rendered page look right; fix the pipeline instead.
- Formalization pipeline: deploys the site for a lemma whose path was created by the [Lemma](../Lemma/AGENTS.md) agent, with LaTeX rendered by the [vue](../client/components/AGENTS.md) agent.
- Everything else is inherited from the parent [`AGENTS.md`](../AGENTS.md).
