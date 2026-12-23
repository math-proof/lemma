/**
 * Lean 4 language extension.
 *
 * Mimics the VSCode Lean 4 extension's "Go to Definition" (F12) for imports:
 * with the caret on `import Lemma.Vector.DropReplicate.eq.Replicate`, F12 opens
 * `Lemma/Vector/DropReplicate/eq/Replicate.lean` in the editor. Modules that
 * live in a Lake dependency (e.g. `Mathlib.…`) are resolved under `.lake/packages`.
 *
 * Chrome reserves F12 for DevTools (the page may never receive it), so
 * Ctrl+F12 — and Cmd+F12 on macOS — are bound to the same command.
 *
 * Field notation on a local function is resolved by the server: on a miss it
 * inspects the file's Lean AST at the caret and retries `Function.<member>`
 * when the receiver has a function type in scope. The client sends the file
 * path and caret line/column with the definition request.
 */

const IMPORT_RE = /^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\p{L}\p{N}_.'«»]+)/u;

/** A Lean identifier character, including `«»`-escaped segments and `'`. */
function isIdentChar(ch) {
	return /[\p{L}\p{N}_'«»]/u.test(ch);
}

/**
 * Dotted name containing the 1-based caret column.
 * `dsimp only [Matrix.band_part, Matrix.of_apply]` yields `Matrix.band_part`
 * or `Matrix.of_apply` depending on the column. A caret sitting just after the
 * name still counts.
 */
export function identifierAt(line, col) {
	const text = String(line || '');
	if (!text) return '';
	const partOfName = (n) => n >= 0 && n < text.length && (isIdentChar(text[n]) || text[n] === '.');
	let i = Math.max(0, (Number(col) || 1) - 1);
	if (i > text.length) i = text.length;
	if (!partOfName(i)) i -= 1;
	if (!partOfName(i)) return '';
	let start = i;
	let end = i + 1;
	while (partOfName(start - 1)) start -= 1;
	while (partOfName(end)) end += 1;
	return text.slice(start, end).replace(/^\.+|\.+$/g, '');
}

/** Lean module name → worktree-relative path ("A.B.c" → "A/B/c.lean"). */
export function moduleToPath(moduleName) {
	const parts = [];
	let part = '';
	let escaped = false;
	for (const ch of moduleName) {
		if (ch === '«') { escaped = true; continue; }
		if (ch === '»') { escaped = false; continue; }
		if (ch === '.' && !escaped) { parts.push(part); part = ''; continue; }
		part += ch;
	}
	if (part) parts.push(part);
	return parts.length ? parts.join('/') + '.lean' : '';
}

async function lookupDefinition(name, context) {
	try {
		const url = new URL('api/lean/definition.json', document.baseURI || location.href);
		url.searchParams.set('name', name);
		// Let the server resolve local field notation (e.g. `θ.rotaryOn`) with
		// its Lean AST. Only repo-relative files are readable there; external
		// toolchain sources keep the direct-name lookup behavior.
		if (context?.path && !String(context.path).startsWith('/')) {
			url.searchParams.set('path', context.path);
			if (context.getCaretLine) url.searchParams.set('line', String(context.getCaretLine() || 1));
			if (context.getCaretColumn) url.searchParams.set('column', String(context.getCaretColumn() || 1));
		}
		const res = await fetch(url);
		return await res.json();
	} catch {
		return null;
	}
}

async function gotoDefinition(context) {
	const line = context.getCurrentLine();
	const match = line && IMPORT_RE.exec(line);
	if (match) {
		const rel = moduleToPath(match[1]);
		if (!rel) return false;
		const opened = await context.openLeanModule(match[1]);
		if (!opened) context.showError(`Go to definition: cannot find ${rel}`);
		return opened;
	}
	const name = identifierAt(line, context.getCaretColumn ? context.getCaretColumn() : 1);
	if (!name) return false;
	// On a direct-name miss the server may resolve local field notation using
	// the file's Lean AST (e.g. `θ.rotaryOn` → `Function.rotaryOn`).
	const data = await lookupDefinition(name, context);
	if (!data || !data.ok || !data.path) {
		context.showError(`Go to definition: cannot find ${name}`);
		return false;
	}
	const opened = await context.openFileAt(data.path, data.line, data.column);
	if (!opened) context.showError(`Go to definition: cannot find ${data.path}`);
	return opened;
}

export default {
	id: 'lean4',
	name: 'Lean 4',
	// VSCode `activationEvents: ["onLanguage:lean"]`
	when: (context) => context.languageId === 'lean',
	keybindings: [
		{ key: 'F12', command: 'lean4.gotoDefinition' },
		{ key: 'F12', ctrl: true, command: 'lean4.gotoDefinition' },
		{ key: 'F12', meta: true, command: 'lean4.gotoDefinition' },
	],
	commands: {
		'lean4.gotoDefinition': gotoDefinition,
	},
};
