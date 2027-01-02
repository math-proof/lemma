import { pythonLanguage } from '@codemirror/lang-python';

const value = (text, node) => text.slice(node.from, node.to);

function declaration(scope, text, name) {
	let match;
	for (let node = scope.firstChild; node; node = node.nextSibling) {
		const def = node.name === 'DecoratedStatement' ? node.lastChild : node;
		if (!['ClassDefinition', 'FunctionDefinition', 'AssignStatement'].includes(def.name)) continue;
		const id = def.getChild('VariableName');
		if (id && value(text, id) === name && (def.name !== 'AssignStatement' || id.from === def.from))
			match = id;
	}
	return match;
}

function imported(scope, text, name, member, offset) {
	for (const stmt of scope.getChildren('ImportStatement')) {
		const keyword = stmt.getChild('import');
		if (!keyword) continue;
		const from = stmt.getChild('from');
		const prefix = from && text.slice(from.to, keyword.from).replace(/\s/g, '');
		if (prefix && offset < keyword.from && offset >= stmt.from) return { module: prefix };
		let item = '', alias = '', start = keyword.to;
		for (let n = keyword.nextSibling; ; n = n.nextSibling) {
			if (!n || n.name === ',') {
				if (item && ((alias || item) === name || (offset >= start && offset <= (n?.from ?? stmt.to))))
					return from ? { module: prefix, symbol: item } : { module: item, symbol: member };
				if (!n) break;
				item = alias = '';
				start = n.to;
			} else if (n.prevSibling?.name === 'as') alias = value(text, n);
			else if (n.name === 'VariableName' || n.name === '.') item += value(text, n);
		}
	}
}

function openAt(context, path, text, id) {
	const lines = text.slice(0, id.from).split('\n');
	return context.openFileAt(path, lines.length, lines.at(-1).length + 1);
}

async function gotoDefinition(context) {
	const path = context.path;
	const line = context.getCaretLine(), col = context.getCaretColumn();
	const text = await context.readFile(path);
	if (text == null) return false;
	const offset = text.split('\n', line).slice(0, -1).join('\n').length + (line > 1 ? 1 : 0) + col - 1;
	const tree = pythonLanguage.parser.parse(text);
	const isName = n => ['VariableName', 'PropertyName'].includes(n.name);
	let id = tree.resolveInner(offset, 1);
	if (!isName(id)) id = tree.resolveInner(offset, -1);
	if (!isName(id)) return false;
	const member = id.name === 'PropertyName' ? value(text, id) : null;
	const name = value(text, member ? id.parent.firstChild : id);
	let binding;
	for (let scope = id.parent; scope; scope = scope.parent) {
		if (scope.name !== 'Body' && scope.name !== 'Script') continue;
		if (member && name === 'self' && scope.parent?.name !== 'ClassDefinition') continue;
		const local = declaration(scope, text, member && name === 'self' ? member : name);
		if (local && (!member || name === 'self')) return openAt(context, path, text, local);
		binding = imported(scope, text, name, member, id.from);
		if (binding) break;
	}
	if (binding) {
		const { module, symbol } = binding;
		const dots = module.match(/^\.*/)[0].length;
		const dirs = path.split('/').slice(0, -1);
		if (dots > dirs.length) return false;
		const roots = dots ? [dirs.slice(0, dirs.length - dots + 1).join('/')] : ['', dirs.join('/')];
		for (const root of new Set(roots)) {
			const base = [root, ...module.slice(dots).split('.')].filter(Boolean).join('/');
			const modules = [base];
			if (symbol) modules.push(base + '/' + symbol);
			for (const mod of modules) for (const file of [mod + '.py', mod + '/__init__.py']) {
				const source = await context.readFile(file);
				if (source == null) continue;
				if (!symbol || mod !== base)
					return context.openFile(file);
				const target = declaration(pythonLanguage.parser.parse(source).topNode, source, symbol);
				if (target) return openAt(context, file, source, target);
			}
		}
	}
	context.showError(`Go to definition: cannot find ${member || name}`);
	return false;
}

export default {
	id: 'python',
	name: 'Python',
	when: context => /\.pyi?$/i.test(context.path || ''),
	keybindings: [{}, { ctrl: true }, { meta: true }].map(modifier =>
		({ ...modifier, key: 'F12', command: 'python.gotoDefinition' })),
	commands: { 'python.gotoDefinition': gotoDefinition },
};
