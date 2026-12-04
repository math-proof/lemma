# parser

- Owns `server/parser/**` only. Everything else is inherited from the parent [`AGENTS.md`](../AGENTS.md) and the root [`AGENTS.md`](../../AGENTS.md); this file adds parser-local rules, it does not restate them.

## Layout

| Path | Role |
| --- | --- |
| `lean.js` | Entry point: `tokenize`, `LeanParser` (caret-driven `build`), `compile`, `parseTheoremFile`, and the import/export of every family module. |
| `lean/base.js` | `Lean` AST base: `Lean.classes` registry, source-line stamps (`line`, `height`, `lineSpan`), `toJSON`, `strFormat` / `strArgs` reprinting. |
| `lean/*.js` | One family per file (`arithmetic`, `bigops`, `tactic`, `module`, …). Each registers the classes it defines. |
| `node.js` | `Node` / `IndentedNode` / `AbstractParser` shared mechanics. |
| `markdown.js`, `xml.js` | Non-Lean formats; same node style, different entry points. |
| `lean/json2regex.js` | `toJSON` tree → hole-regex stored in `scripts/json/regression/*.json`. |
| `*.test.js` | Local-only tests (gitignored by root `.gitignore`); not shipped. |

## Parser model

- `tokenize` is a flat token stream; `LeanParser.build` walks it left to right, keeps a `LeanCaret` as the insertion point, and flushes statements into a `LeanModule`.
- `Lean.currentLine` is set by `start_idx` and stamped onto nodes at construction; `line` may also be derived from the first non-caret child. Preserve line handling when moving nodes.
- `String(node)` must reprint the original source. `render2vue` output is consumed by the Vue client; `toJSON` shape is consumed by `json2regex` and the regression JSON. Treat both as contracts.
- A failed parse surfaces as a thrown error or a degraded tree; the caller falls back to a regex stub. Fix the parser rather than the input — never edit Lean sources to make a page look right (parent [`AGENTS.md`](../AGENTS.md)).

## Adding or editing a family

- `import { Lean } from './base.js';` and register every class with `static { this.register(); }`.
- Import only the direct `extends` base. Every other class is resolved at call time through `const L = Lean.classes;` so the import graph follows the inheritance tree.
- `lean/utility.js` and `base.js` form an import cycle: nothing in `utility.js` may read `Lean` at module top level.
- A new module must be imported in `lean.js` for its `static` registration to run, even when nothing is re-exported; add it to the `export` block only when other modules need the names.
- Derive operator → class mappings from `token2classname` / `leanRelationalTokens` instead of duplicating literal lists in a family.
- Keep the file header comment: the abstract class, who extends it, and the base-class import rule.

## Tests

- Run one file directly: `node server/parser/lean/vecCons.latex.test.js`; run the suite with `node --test server/parser/`.
- A fix needs a `*.test.js` asserting the parsed shape and/or LaTeX, plus a reprint check (`String(compile(src))`) when printing changed.
- Ad-hoc probes and dump scripts go in the gitignored `tmp/` folder (root rule), never in `server/parser/`.

## Escalation

- Changes outside `server/parser/` (server views, `server/lean`, client components, Lean sources) go through the owning folder agent via the inter-agent communication rules in the root [`AGENTS.md`](../../AGENTS.md). You may run prebuilt `scripts/` tools.
