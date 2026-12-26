import fs from 'node:fs';
import { declarationWarnings } from './lint/declarationAttribute.js';
import { pathToFileURL } from 'node:url';
import { compile } from '../server/parser/lean.js';
import { cls } from './lemmaSection.js';
import { json2pathPatterns } from '../server/parser/lean/json2regex.js';
import { laurentNotationWarnings } from './defPath.js';

function isHeaderOption(node) {
  if (cls(node) !== 'LeanParenthesis') return false;
  const option = node.arg;
  return cls(option) === 'LeanAssign' && ['name', 'priority'].includes(option.lhs?.text);
}

// Drop the binder name, retaining the parser category and repetition in
// the grammar. One representative term suffices for a separated sequence.
function grammarHole(node, macro) {
  let atom = node;
  if (macro && cls(atom) === 'LeanColon' && !atom.syntaxPrecedence) atom = atom.rhs;
  const suffix = { LeanSepBy1: ',+', LeanSepBy: ',*' }[cls(atom)] ?? '';
  if (suffix) {
    if (atom.rhs?.text !== ',') return null;
    atom = atom.lhs;
  }
  if (atom?.syntaxPrecedence) atom = atom.lhs;
  if (cls(atom) !== 'LeanToken' || !['term', 'str'].includes(atom.text)) return null;
  return macro || suffix || atom.text !== 'term' ? atom.text + suffix : '_';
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
  const macro = cls(declaration) === 'LeanMacro';
  const parts = [];
  for (let i = start; i < nodes.length; i++) {
    const node = nodes[i];
    if (cls(node) === 'LeanDoubleQuotes') {
      if (typeof node.arg?.text !== 'string') return null;
      parts.push({ literal: node.arg.text });
    } else {
      const hole = grammarHole(node, macro);
      if (!hole) return null;
      parts.push({ hole });
    }
  }
  // Separate adjacent identifiers at atom boundaries, preserving punctuation
  // and whitespace inside literals such as ".format", " ^ " and ", ".
  let expression = '';
  for (const part of parts) {
    const text = part.hole ? '_' : part.literal;
    if (/[\p{L}\p{N}_]$/u.test(expression) && /^[\p{L}\p{N}_]/u.test(text)) expression += ' ';
    expression += text;
  }
  return {
    category: rhs.text,
    grammar: parts.map(p => p.hole ?? JSON.stringify(p.literal)).join(' '),
    expression,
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
  const root = cls(declaration) === 'LeanMacro' ? 'Macro' : 'Syntax';
  // Postfix keywords like "_ is constant" have no operator in the term
  // parser. The production already supplies the words in their source order.
  if (/^_(?:\s+\p{L}[\p{L}\p{N}]*)+$/u.test(grammar.expression.trim())) {
    const words = grammar.expression.trim().split(/\s+/).slice(1);
    const token = words.map(word => word.replace(/^./u, c => c.toUpperCase())).join('');
    info.expected = `${root}/Term/${token}.lean`;
    return info;
  }
  try {
    const tree = compile(`lemma probe : ${grammar.expression} := by sorry\n`);
    const term = tree.args[0].assignment.lhs.rhs;
    if (String(term).replace(/\s/g, '') !== grammar.expression.replace(/\s/g, '')) return info;
    const json = grammarJSON(term.toJSON({ leaves: new Map(), binders: [] }));
    const token = json2pathPatterns(json)[0]?.token;
    if (token && /^[\p{L}_][\p{L}\p{N}_']*$/u.test(token))
      info.expected = `${root}/Term/${token}.lean`;
  } catch {
    // Custom surface syntax may have no expression parser yet.
  }
  return info;
}

export function syntaxGrammars(source) {
  const { args } = compile(source);
  return args.flatMap(node => ['LeanSyntax', 'LeanMacro'].includes(cls(node))
    ? [{ line: node.line, ...(syntaxPath(node) ?? { unsupported: true }), ...declarationWarnings(node, undefined, laurentNotationWarnings(node)) }] : []);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const file = process.argv[2];
  if (!file) throw new Error('Usage: node scripts/syntaxPath.js <file.lean>');
  console.log(JSON.stringify(syntaxGrammars(fs.readFileSync(file, 'utf8')), null, 2));
}
