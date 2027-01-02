/**
 * JavaScript / TypeScript language extension.
 *
 * Mimics VSCode's "Go to Definition" (F12) on module specifiers: with the caret
 * on `import TerminalPanel from "./TerminalPanel.vue";` in a .vue/.js/.mjs file,
 * F12 opens `client/components/TerminalPanel.vue`. Relative specifiers are
 * resolved against the current file's directory; extensionless imports are
 * probed with the usual extensions and index files.
 *
 * Chrome reserves F12 for DevTools (the page may never receive it), so Ctrl+F12
 * — and Cmd+F12 on macOS — are bound to the same command.
 */

import { javascriptLanguage, typescriptLanguage } from '@codemirror/lang-javascript';

/** Module specifier on an import / export / require line, if any. */
export function importSpecifier(line) {
	if (!line) return null;
	const patterns = [
		/\bfrom\s*['"]([^'"]+)['"]/,             // import … from '…' / export … from '…'
		/\bimport\s*\(\s*['"]([^'"]+)['"]/,      // import('…')
		/\brequire\s*\(\s*['"]([^'"]+)['"]/,     // require('…')
		/^\s*import\s+['"]([^'"]+)['"]/,         // side-effect import '…'
	];
	for (const re of patterns) {
		const m = re.exec(line);
		if (m) return m[1];
	}
	return null;
}

/** Resolve a relative specifier against the importing file's directory. */
export function resolveRelative(fromPath, spec) {
	if (!spec || !spec.startsWith('.')) return null; // bare package specifier
	if (!fromPath) return null;
	const slash = fromPath.lastIndexOf('/');
	const parts = slash >= 0 ? fromPath.slice(0, slash).split('/') : [];
	for (const seg of spec.split('/')) {
		if (!seg || seg === '.') continue;
		if (seg === '..') {
			if (!parts.length) return null; // escapes the workspace root
			parts.pop();
			continue;
		}
		parts.push(seg);
	}
	return parts.join('/');
}

/** Candidate paths for an extensionless specifier (VSCode-style probing). */
export function candidates(path) {
	const exts = ['.js', '.mjs', '.cjs', '.ts', '.vue'];
	const out = [path];
	if (!/\.[^/]+$/.test(path)) {
		for (const ext of exts) out.push(path + ext);
		for (const ext of exts) out.push(path + '/index' + ext);
	}
	return out;
}

function parseModule(path, text) {
	const language = /\.tsx?$/i.test(path) ? typescriptLanguage : javascriptLanguage;
	return language.parser.parse(text).topNode;
}

function namedImport(path, text, name) {
	for (const statement of parseModule(path, text).getChildren('ImportDeclaration')) {
		const group = statement.getChild('ImportGroup');
		const source = statement.getChild('String');
		if (!group || !source) continue;
		for (const local of group.getChildren('VariableDefinition')) {
			if (text.slice(local.from, local.to) !== name) continue;
			const original = local.prevSibling?.name === 'as' ? local.prevSibling.prevSibling : local;
			if (original) return {
				name: text.slice(original.from, original.to),
				spec: text.slice(source.from + 1, source.to - 1),
			};
		}
	}
}

function exportedPosition(path, text, name) {
	for (const statement of parseModule(path, text).getChildren('ExportDeclaration')) {
		for (let node = statement.firstChild; node; node = node.nextSibling) {
			if (!['ClassDeclaration', 'FunctionDeclaration', 'VariableDeclaration'].includes(node.name)) continue;
			for (const id of node.getChildren('VariableDefinition')) {
				if (text.slice(id.from, id.to) !== name) continue;
				const lines = text.slice(0, id.from).split('\n');
				return { line: lines.length, col: lines.at(-1).length + 1 };
			}
		}
	}
}

async function gotoDefinition(context) {
	const line = context.getCurrentLine();
	const col = context.getCaretColumn() - 1;
	const word = Array.from(line.matchAll(/[$_\p{ID_Start}][$\p{ID_Continue}]*/gu))
		.find(m => m.index <= col && col <= m.index + m[0].length);
	let binding;
	if (word && !/\.vue$/i.test(context.path)) {
		const text = await context.readFile(context.path);
		if (text != null) binding = namedImport(context.path, text, word[0]);
	}
	const spec = binding?.spec ?? importSpecifier(line);
	if (!spec) return false;
	const target = resolveRelative(context.path, spec);
	if (!target) return false;
	for (const candidate of candidates(target)) {
		if (binding) {
			const text = await context.readFile(candidate);
			if (text == null) continue;
			const position = exportedPosition(candidate, text, binding.name);
			if (position) return context.openFileAt(candidate, position.line, position.col);
		}
		if (await context.openFile(candidate)) return true;
	}
	context.showError(`Go to definition: cannot find ${target}`);
	return false;
}

export default {
	id: 'javascript',
	name: 'JavaScript',
	// Applies to the JS-flavoured editors: .js/.mjs/.cjs/.ts/.tsx/.jsx/.vue.
	when: (context) => /\.(vue|mjs|cjs|js|jsx|ts|tsx)$/i.test((context.path) || ''),
	keybindings: [
		{ key: 'F12', command: 'javascript.gotoDefinition' },
		{ key: 'F12', ctrl: true, command: 'javascript.gotoDefinition' },
		{ key: 'F12', meta: true, command: 'javascript.gotoDefinition' },
	],
	commands: {
		'javascript.gotoDefinition': gotoDefinition,
	},
};
