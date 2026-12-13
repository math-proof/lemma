# md

Agent scope: `md/` (agent name `md`). Inherits the root [`AGENTS.md`](../AGENTS.md).

Markdown the site publishes: the multilingual landing page, the arXiv papers with their Zhihu writeups, and standalone essays. Lean sources are out of scope; the per-paper rules are in [arxiv](arxiv/AGENTS.md).

## Layout

| Path | Role |
| :---: | :--- |
| `en/home.md`, `zh/home.md`, `fr/home.md` | Landing page text, one file per language. |
| `arxiv/<paper>/` | arXiv paper (`main.tex`, `refs.bib`, `main.bbl`, `main.pdf`) plus its Zhihu `*.md`; rules in [arxiv](arxiv/AGENTS.md). |
| `<Chinese title>.md` | Standalone Zhihu essay, e.g. `财富自由论.md`. |

## Serving

`server/lean/markdown.js` decides how these files reach the site. Do not edit it from here; report changes to the [server](../server/AGENTS.md) agent.

- Every `md/**/*.md` except the three `home.md` renders as a Vue page at `/lean/md/<path>` with its raw text, and `/lean/md/` lists directories. New files need no registration.
- The landing page text is read directly from `md/<lang>/home.md`, with the language picked from `Accept-Language`. `HOME_LANGS` fixes `en`, `zh`, `fr`; adding a language is a server change.
- The landing page is served at `/lean/`, not at `/lean/md/<lang>/`. Relative links in `home.md` resolve from `/lean/`:
  - lemma pages: `../?lemma=…` (the server rewrites `](../?` to `](?`)
  - repo files: `md/arxiv/…` without a `../` prefix
- `homeLandingHtml` keeps the text from the first `# ` heading on, strips `<script>` blocks, and appends the ICP footer and the count script. Do not paste the footer into `home.md`.
- `<label id="count">` and `<label id="lines">` hold runtime numbers. Keep both labels; the text between the tags is a placeholder.

## `home.md`

- Keep the three languages section-for-section in sync: same domain bullets, same `?lemma=` links, same example papers, same closing paragraphs. A change to one language is a change to all three.
- Hyperlink hygiene follows the Zhihu rule in [arxiv](arxiv/AGENTS.md): `[text](url)` free of LaTeX, code spans, and `'`; a lemma name containing `'` uses `%27` in the `?lemma=` URL.
- A paper appears under its domain bullet in every language: `zh` links the paper's Zhihu `*.md`; `en`/`fr` currently link the paper `main.pdf` and switch to the arXiv URL once accepted.
- Standalone `*.md` essays follow the same hyperlink rules, `#`/`##`-only headings, and Zhihu anonymity (no author line).

## Lemma links

- `?lemma=` paths are Lean module paths, which the [Lemma](../Lemma/AGENTS.md) agent can rename. A rename makes the links under `md/` 404, so grep for the old path and update every affected file in this folder.
