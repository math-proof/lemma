# client

## Vue component style

The [vue.js](js/vue.js) wrapper provides an **Options API-style interface** built on Vue 3’s **Composition API**. To keep components simple and readable, write them in Options API style inside `new Vue({ ... })`. Put state in `data()`, derived values in `computed`, and handlers in `methods`. Use the wrapper’s `$refs` and lifecycle hooks.

## Client scope and build

- Owns the browser-side code for this site, including the `Markdown*.vue` components that turn a lemma page payload into HTML — markdown nodes, headings, lists, tables, code blocks, and LaTeX (`MarkdownLatex.vue`).
- Never edit Lean sources or the `server/` parser/payload to work around a display bug; report the needed AST/payload change to the owning folder instead.
- Formalization pipeline: renders the LaTeX of a lemma whose path was created by the [Lemma](../Lemma/AGENTS.md) agent; the page itself is built and served by the [server](../server/AGENTS.md) Node.js server.
- The browser does not compile `.vue` files. Vite precompiles them. From the repo root, `npm run build:vue` runs `vite build` (`vite.config.js`): `client/js/vuePages.js` maps every `client/components/*.vue` to a chunk and loads the one `createApp` names. The same build bundles CodeMirror; that entry and its rebuild rule are in [js](js/AGENTS.md).
- That build writes `dist/vue/pages.js`, `dist/vue/codemirror.js`, one chunk per page under `dist/vue/chunks/*.js`, and `dist/vue/assets/style.css`. Pages load `dist/vue/pages.js`.
- `client/parser/markdown.js`, `xml.js`, and `newline.js` are the markdown parser the Vue pages import. They use `server/parser/node.js` for the shared node base. The `lemma` process does not load them.
- `client/js/lean-tactics.js` is an alphabetically sorted list of Lean tactics.
- After any change to a `client/components/*.vue` file or to `client/parser/`, run `npm run build:vue` again before the change is done. A source edit that is not rebuilt is invisible on the site.
- Everything else is inherited from the parent [root](../AGENTS.md).

## VS Code asset references

Use the installed VS Code build as a reference for component styling. Look under `<vscode-install-dir>/<build-id>/resources/app`. Use the WSL path to your local Microsoft VS Code installation for `<vscode-install-dir>`. The build directory varies by install. The paths below are relative to `resources/app` unless shown as absolute paths.

- **`out/media/codicon.ttf`** is the glyph font from the official VS Code install. The site serves it at `/lean/ico/codicon.ttf`.
- **`~/.vscode-server/extensions/leanprover.lean4-<version>/dist/loogleview/static/codicons/codicon.css`** is the bundled name-to-codepoint catalog. Look for an installed `leanprover.lean4-*` directory, since versions vary. Example mappings are `files` → `\eaf0`, `search` → `\ea6d`, and `source-control` → `\ea68`. Use the catalog with the font to identify glyphs.
- **`out/vs/workbench/workbench.desktop.main.css`** covers layout, metrics, and styling, including values such as `--vscode-sash-size: 4px`. Resolve individual icon codepoints through the Codicon catalog.
- **`out/vs/workbench/workbench.desktop.main.js`** contains theme color defaults (for example, `focusBorder` may be `#007FD4` depending on the theme) and view-container icon IDs (for example, Explorer uses `files`). Search this minified bundle when the CSS lacks the detail you need.
- **`out/vs/workbench/api/node/extensionHostProcess.js`** is a reference for Search view behavior involving the extension host.
- **`resources/win32/code.ico`** is the app/window icon. Use it for the browser favicon and use Codicons for in-app glyphs.
