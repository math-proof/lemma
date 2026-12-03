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
 */

const IMPORT_RE = /^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.'«»]+)/;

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

async function gotoDefinition(context) {
	const line = context.getCurrentLine();
	const match = line && IMPORT_RE.exec(line);
	if (!match) return false;
	const rel = moduleToPath(match[1]);
	if (!rel) return false;
	const opened = await context.openLeanModule(match[1]);
	if (!opened) context.showError(`Go to definition: cannot find ${rel}`);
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
