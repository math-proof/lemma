# Lemma path patterns

`scripts/lemmaPath.js` takes the parsed expression's `toJSON()` output and uses
`json2pathPatterns` in `server/parser/lean/json2regex.js` to generate base and plural
patterns and DAG-based suggestions. The path checker uses `suggestionMatches`
from the same module.

The parser represents binders and their bodies as follows.

## Expect / Prob / Var

Binder sugars now promote to `LeanBigOperator` subclasses in `server/parser/lean/bigops.js`:

| Surface | AST class | bound | scope | pathToken |
|---------|-----------|-------|-------|-----------|
| `𝔼[binder](body)` | `LeanExpect` | binder | Parenthesis | `Expect` |
| `ℙ[π](event)` / `ℙ[π]{event}` | `LeanProb` | `π` | Parenthesis/Brace | `Prob` |
| `𝕍𝕒𝕣[binder](body)` | `LeanVar` | binder | Parenthesis | `Var` |

Mathlib `Var[Y]` / `Var[x \| m]` (no body delimiter) stays plain `LeanGetElem` — do not treat as `LeanVar`.

## Limits ops max/min/sup/inf/max⁻¹/min⁻¹

Binder sugars promote to `LeanLimitsBigOp` subclasses in `server/parser/lean/bigops.js`:

| Surface | AST class | pathToken |
|---------|-----------|-----------|
| `max[binder] body` | `Lean_max` | `Max` |
| `min[…] body` | `Lean_min` | `Min` |
| `sup[…] body` | `Lean_sup` | `Sup` |
| `inf[…] body` | `Lean_inf` | `Inf` |
| `max⁻¹[…] body` | `Lean_argmax` | `ArgMax` |
| `min⁻¹[…] body` | `Lean_argmin` | `ArgMin` |

Walk via `.bound` / `.scope` (same contract as `LeanExpect` / `Lean_partial`).
Legacy fallback: `GetElem(limitsOp, binder)` + SpaceSeparated body (pre-promote / incomplete).
`LeanGetElem.limitsOperator` remains for colon newline-body detection and plain-GetElem latex fallback.
Unicode `⨅`/`⨆` stay `LeanInf`/`LeanSup` — not these classes.
Bare `max` / ordinary `x[i]` stay Token / GetElem.
