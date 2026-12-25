import fs from 'node:fs';
import { pathToFileURL } from 'node:url';
import { compile } from '../server/parser/lean.js';
import { cls } from './lemmaSection.js';
import { json2pathPatterns } from '../server/parser/lean/json2regex.js';

function isHeaderOption(node) {
  if (cls(node) !== 'LeanParenthesis') return false;
  const option = node.arg;
  return cls(option) === 'LeanAssign' && ['name', 'priority'].includes(option.lhs?.text);
}

/** Normalize only the declaration's own production. Unsupported grammars return null. */
export function termGrammar(declaration) {
  const production = declaration.production;
  if (production?.rhs?.text !== 'term') return null;
  const { lhs, rhs } = production;
  const nodes = cls(lhs) === 'LeanArgsSpaceSeparated' ? lhs.args : [lhs];
  let start = 0;
  while (isHeaderOption(nodes[start])) start++;
  if (start === nodes.length) return null;
  const parts = [];
  for (let i = start; i < nodes.length; i++) {
    const node = nodes[i];
    if (cls(node) === 'LeanDoubleQuotes') {
      if (typeof node.arg?.text !== 'string') return null;
      parts.push({ literal: node.arg.text });
    } else if ((node?.syntaxPrecedence ? node.lhs : node)?.text === 'term') {
      parts.push({ hole: true });
    } else return null;
  }
  return {
    category: rhs.text,
    grammar: parts.map(p => p.hole ? '_' : JSON.stringify(p.literal)).join(' '),
    expression: parts.map(p => p.hole ? '_' : p.literal).join(''),
  };
}

// A list literal is represented by an array in term JSON. Keep it distinct
// from the array of arguments belonging to an operator such as Pow.
function grammarJSON(value) {
  if (Array.isArray(value)) return { List: value.map(grammarJSON) };
  if (!value || typeof value !== 'object') return value;
  return Object.fromEntries(Object.entries(value).map(([key, args]) =>
    [key, Array.isArray(args) ? args.map(grammarJSON) : grammarJSON(args)]));
}

export function syntaxPath(declaration) {
  const grammar = termGrammar(declaration);
  if (!grammar) return null;
  const info = { ...grammar };
  try {
    const tree = compile(`lemma probe : ${grammar.expression} := by sorry\n`);
    const term = tree.args[0].assignment.lhs.rhs;
    if (String(term).replace(/\s/g, '') !== grammar.expression.replace(/\s/g, '')) return info;
    const json = grammarJSON(term.toJSON({ leaves: new Map(), binders: [] }));
    const token = json2pathPatterns(json)[0]?.token;
    if (token && /^[\p{L}_][\p{L}\p{N}_']*$/u.test(token))
      info.expected = `Syntax/Term/${token}.lean`;
  } catch {
    // Custom surface syntax may have no expression parser yet.
  }
  return info;
}

export function syntaxGrammars(source) {
  const { args } = compile(source);
  return args.flatMap(node => cls(node) === 'LeanSyntax'
    ? [{ line: node.line, ...(syntaxPath(node) ?? { unsupported: true }) }] : []);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const file = process.argv[2];
  if (!file) throw new Error('Usage: node scripts/syntaxPath.js <file.lean>');
  console.log(JSON.stringify(syntaxGrammars(fs.readFileSync(file, 'utf8')), null, 2));
}
