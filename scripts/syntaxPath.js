import fs from 'node:fs';
import path from 'node:path';
import { REPO_ROOT } from '../server/lean/modulePath.js';
import { moduleHeader, moduleStem } from './prune_import.js';
import { declarationWarnings, pathBodyWarnings } from './lint/declarationAttribute.js';
import { pathToFileURL } from 'node:url';
import { compile } from '../server/parser/lean.js';
import { cls } from './lemmaSection.js';
import { json2pathPatterns } from '../server/parser/lean/json2regex.js';
import { compileForDefPath, defSignature, laurentNotationWarnings } from './defPath.js';
import { blankLeanComments } from './lint/scan.js';
import { headerSpacing, openHeader } from './lint/headerRules.js';

export const macroRoot = 'Syntax/Macro';
export const elabRoot = 'Syntax/Elab';
const inline = new WeakSet();
export const isInlineElab = node => inline.has(node);
const pathRoot = node => isInlineElab(node) ? elabRoot : cls(node) === 'LeanMacro' ? macroRoot : 'Syntax';

// The parser understands inline macro bodies. Parse those to retain command
// boundaries, then parse the anonymous grammar using the ordinary syntax AST.
export function compileSyntax(source, parse = compile) {
  if (!/\belab\b/.test(source)) return parse(source);
  const mask = blankLeanComments(source);
  const headers = new Map();
  const rewritten = source.split('');
  for (const m of mask.matchAll(/^([ \t]*(?:(?:scoped|local|private|public|meta)[ \t]+)*)elab(?=[:\s])/gm)) {
    const start = m.index + m[1].length;
    const line = mask.slice(0, start).split('\n').length;
    const header = mask.slice(start).match(/^elab\b(?:(?!=>)[\s\S])*?:\s*(term|tactic|command|conv)\b(?:\s*<=\s*[\p{L}_][\p{L}\p{N}_'?!]*)?\s*=>/u);
    if (!header) continue;
    const end = header[0].lastIndexOf(':');
    const binder = header[0].indexOf('<=', end);
    if (binder >= 0) {
      for (let i = start + binder; i < start + header[0].length - 2; i++)
        if (mask[i] !== '\n') rewritten[i] = ' ';
    }
    let grammar = source.slice(start + 4, start + end);
    // Exclude the command precedence and parser precedences (term:51 etc.).
    const names = header[0].slice(4, end).matchAll(/(?<![:\p{L}\p{N}_'])[\p{L}_][\p{L}\p{N}_'?!]*[ \t]*:(?!=|\s*(?:max|min|lead|arg|\d+)\b)/gu);
    for (const name of [...names].reverse())
      grammar = grammar.slice(0, name.index) + grammar.slice(name.index + name[0].length);
    headers.set(line, 'syntax' + grammar + ': ' + header[1]);
    rewritten.fill('', start, start + 4);
    rewritten[start] = 'macro';
  }
  const tree = parse(rewritten.join(''));
  for (let node of tree.args) {
    while (node.localCommand) node = node.localCommand;
    if (cls(node) !== 'LeanMacro' || !headers.has(node.line)) continue;
    const production = compile(headers.get(node.line)).args[0].production;
    Object.defineProperty(node, 'production', {value: production});
    inline.add(node);
  }
  return tree;
}

function isHeaderOption(node) {
  if (cls(node) !== 'LeanParenthesis') return false;
  const option = node.arg;
  return cls(option) === 'LeanAssign' && ['name', 'priority'].includes(option.lhs?.text);
}

function commaSuffix(node) {
  if (!node?.tightLeft || node.arg?.text !== ',') return '';
  return { LeanSyntaxMany1: ',+', LeanSyntaxMany: ',*' }[cls(node)] ?? '';
}

const grammarText = nodes => nodes.map((n, i) =>
  (i && !commaSuffix(n) && !isSepBy1(nodes[i - 1], n) ? ' ' : '') + String(n)).join('');

// Macro binder categories keep the flat suffix inside the colon's RHS.
function grammarHole(node, macro) {
  let atom = node;
  if (macro && cls(atom) === 'LeanColon' && !atom.syntaxPrecedence) atom = atom.rhs;
  const suffix = macro && cls(atom) === 'LeanArgsSpaceSeparated' && atom.args.length === 2
    ? commaSuffix(atom.args[1]) : '';
  if (suffix) atom = atom.args[0];
  if (atom?.syntaxPrecedence) atom = atom.lhs;
  if (cls(atom) !== 'LeanToken' || !['term', 'str', 'binderIdent', 'ident'].includes(atom.text)) return null;
  return macro || suffix || atom.text !== 'term' ? atom.text + suffix : '_';
}

const atoms = node => cls(node) === 'LeanArgsSpaceSeparated' ? node.args : [node];

// Capture earlier definitions at their declaration site. Only bare parser
// references expand. Quoted tokens and the name option stay literal.
function expandAtoms(nodes, helpers) {
  const result = [];
  for (const node of nodes) {
    const binding = cls(node) === 'LeanToken' && helpers.get(node.text);
    if (binding) result.push(...binding);
    else result.push(node);
  }
  return result;
}

// Resolve project parsers only when a production mentions a non-builtin atom.
// Each module has its own visible bindings. Only public edges re-export them.
function importedHelpers(source, read = readModule) {
  const cache = new Map();
  function exportsOf(name) {
    if (cache.has(name)) return cache.get(name);
    const exported = new Map();
    cache.set(name, exported);
    const text = read(name);
    if (!text) return exported;
    const { imports, legacy } = moduleHeader(text);
    const hasParser = /^\s*syntax\s+[\p{L}_][\p{L}\p{N}_']*\s*:=/mu.test(text);
    const visible = new Map();
    for (const entry of imports) {
      if (!legacy && !entry.public && !hasParser) continue;
      for (const [key, value] of exportsOf(entry.module)) {
        visible.set(key, value);
        if (legacy || entry.public) exported.set(key, value);
      }
    }
    if (hasParser) {
      let tree;
      try { tree = compile(productionSource(text)); }
      catch { return exported; }
      for (const node of tree.args) {
        if (!node.isNamedParser) continue;
        const key = node.assignment.lhs.text;
        const value = expandAtoms(atoms(node.assignment.rhs), visible);
        visible.set(key, value);
        exported.set(key, value);
      }
    }
    return exported;
  }
  const helpers = new Map();
  for (const entry of moduleHeader(source).imports)
    for (const [key, value] of exportsOf(entry.module)) helpers.set(key, value);
  return helpers;
}

function helperScope(source, tree, read) {
  const local = new Map();
  let imported = treeImports.get(tree);
  return {
    set: (name, value) => local.set(name, value),
    get(name) {
      if (local.has(name)) return local.get(name);
      if (['term', 'ident', 'str', 'binderIdent', 'noWs', 'withoutPosition', 'location'].includes(name)) return;
      if (!imported) {
        imported = importedHelpers(source(), read);
        if (tree) treeImports.set(tree, imported);
      }
      return imported.get(name);
    },
  };
}

const treeImports = new WeakMap();
function precedingHelpers(declaration) {
  const tree = declaration.parent;
  const helpers = helperScope(() => (tree?.args ?? []).filter(n => cls(n) === 'LeanImport').join('\n'), tree);
  for (const sibling of tree?.args ?? []) {
    if (sibling === declaration) break;
    if (sibling.isNamedParser)
      helpers.set(sibling.assignment.lhs.text, expandAtoms(atoms(sibling.assignment.rhs), helpers));
  }
  return helpers;
}

const groupedQuantifier = node => ['LeanSyntaxMany1', 'LeanSyntaxMany', 'LeanSyntaxOptional'].includes(cls(node));

function isSepBy1(node, group) {
  return cls(node) === 'LeanToken' && node.text === 'sepBy1' && cls(group) === 'LeanParenthesis';
}

function separatedItem(group) {
  const args = group.arg;
  if (cls(args) !== 'LeanArgsCommaSeparated' || args.args.length !== 2) return;
  const [body, separator] = args.args;
  if (cls(separator) === 'LeanDoubleQuotes' && !separator.prefix) return {body, separator};
}

// Include one occurrence so optional operators contribute to the path.
// Formatting directives and lookahead do not consume sample tokens.
function sampleAtoms(nodes, helpers, active = new Set()) {
  const sample = [];
  for (let i = 0; i < nodes.length; i++) {
    const node = nodes[i];
    if (isSepBy1(node, nodes[i + 1])) {
      const pair = separatedItem(nodes[++i]);
      if (!pair || active.has(node)) return null;
      active.add(node);
      const item = sampleAtoms(expandAtoms(atoms(pair.body), helpers), helpers, active);
      active.delete(node);
      if (!item?.length) return null;
      sample.push(...item, pair.separator, ...item);
    } else if (commaSuffix(node)) sample.push(node);
    else if (groupedQuantifier(node)) {
      if (active.has(node) || cls(node.arg) !== 'LeanParenthesis') return null;
      active.add(node);
      const inner = sampleAtoms(expandAtoms(atoms(node.arg.arg), helpers), helpers, active);
      active.delete(node);
      if (!inner) return null;
      sample.push(...inner);
    } else if (!(cls(node) === 'LeanToken' && node.text === 'ppSpace') &&
               !(cls(node) === 'LeanDoubleQuotes' && node.prefix === '!')) sample.push(node);
  }
  return sample;
}

// A do-body containing assignments can wrap the macro's => in LeanAssign
// nodes. Follow only the left spine, never a command quotation in the body.
function commandPath(declaration) {
  const macro = cls(declaration) === 'LeanMacro';
  let production = declaration.production;
  if (!production && macro) {
    let body = declaration.assignment;
    while (cls(body) === 'LeanAssign') body = body.lhs;
    if (cls(body) === 'LeanRightarrow') production = body.lhs;
  }
  if (cls(production) !== 'LeanColon' || !['command', 'conv'].includes(production.rhs?.text)) return null;
  let lhs = production.lhs;
  let suffix = '';
  // A final binder such as alts:(ppLine ...)+ can parse as a colon
  // over the preceding atoms with a trailing addition and an empty RHS.
  if (cls(lhs) === 'LeanColon' && cls(lhs.rhs) === 'LeanAdd' &&
      cls(lhs.rhs.lhs) === 'LeanParenthesis' && cls(lhs.rhs.rhs) === 'LeanCaret') {
    suffix = ':' + String(lhs.rhs.lhs) + '+';
    lhs = lhs.lhs;
  }
  const nodes = atoms(lhs).filter(n => !isHeaderOption(n));
  const head = nodes[0];
  if (cls(head) !== 'LeanDoubleQuotes' || head.prefix) return null;
  const keyword = head.arg?.text?.trim();
  if (!keyword || !/^#?\p{L}[\p{L}\p{N}]*(?:_[\p{L}\p{N}]+)*$/u.test(keyword)) return null;
  const token = keyword.replace(/^#/, '').split('_').map(s => s.replace(/^./u, c => c.toUpperCase())).join('');
  const category = production.rhs.text;
  return { category, grammar: grammarText(nodes) + suffix,
    expression: keyword, expected: `${pathRoot(declaration)}/${category === 'conv' ? 'Conv' : 'Command'}/${token}.lean` };
}

/** Keep grammar constraints separate from the representative expression. */
export function termGrammar(declaration, placeholder = '_', helpers = precedingHelpers(declaration), separator = ',') {
  const production = declaration.production;
  if (!['term', 'tactic'].includes(production?.rhs?.text)) return null;
  const { lhs, rhs } = production;
  const nodes = expandAtoms(atoms(lhs), helpers);
  let start = 0;
  while (isHeaderOption(nodes[start])) start++;
  if (start === nodes.length) return null;
  const macro = pathRoot(declaration) === macroRoot;
  const parts = [];
  const detailed = rhs.text === 'tactic' || nodes.some((n, i) => isSepBy1(n, nodes[i + 1]) ||
    groupedQuantifier(n) || grammarHole(n, macro)?.startsWith('ident'));
  const sample = sampleAtoms(nodes.slice(start), helpers);
  if (!sample?.length) return null;
  for (let i = 0; i < sample.length; i++) {
    let node = sample[i];
    if (rhs.text === 'tactic' && node.text === 'location') {
      parts.push({literal: ' at '}, {hole: 'ident'});
      continue;
    }
    const suffix = commaSuffix(node);
    if (suffix) {
      if (!parts.at(-1)?.hole) return null;
      parts.at(-1).hole += suffix;
      continue;
    }
    if (cls(node) === 'LeanToken' && node.text === 'noWs') continue;
    if (cls(node) === 'LeanToken' && node.text === 'withoutPosition') {
      if (cls(sample[i + 1]) !== 'LeanParenthesis') return null;
      const inner = atoms(sample[++i].arg);
      if (inner.length !== 1) return null;
      node = inner[0];
    }
    if (cls(node) === 'LeanDoubleQuotes') {
      if (typeof node.arg?.text !== 'string') return null;
      if (node.prefix) return null;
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
    // A tight "|_" is a different token in the expression parser.
    const text = part.hole?.endsWith(',+') ? placeholder + separator + placeholder :
      part.hole ? placeholder : part.literal === '|' ? ' | ' : part.literal;
    if (/[\p{L}\p{N}_]$/u.test(expression) && /^[\p{L}\p{N}_]/u.test(text)) expression += ' ';
    expression += text;
  }
  return {
    category: rhs.text,
    grammar: detailed ? grammarText(nodes.slice(start)) :
      parts.map(p => p.hole ?? JSON.stringify(p.literal)).join(' '),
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

export function syntaxPath(declaration, helpers) {
  const command = commandPath(declaration);
  if (command) return command;
  const root = pathRoot(declaration);
  const production = declaration.production;
  const nodes = atoms(production?.lhs).filter(n => !isHeaderOption(n));
  const head = nodes[0]?.arg?.text?.trim();
  const grammar = termGrammar(declaration, '_', helpers);
  if (root !== macroRoot && production?.rhs?.text === 'tactic' &&
      /^[\p{L}][\p{L}\p{N}_]*$/u.test(head ?? '')) {
    const token = head.split('_').map(s => s.replace(/^./u, c => c.toUpperCase())).join('');
    return {...(grammar ?? {category:'tactic', grammar:grammarText(nodes), expression:head}),
      expected: `${root}/Tactic/${token}.lean`};
  }
  if (!grammar) return null;
  const info = { ...grammar };
  if (root !== macroRoot && grammar.category === 'term' && /^\p{L}[\p{L}\p{N}]*%$/u.test(head ?? '')) {
    const token = head.slice(0, -1).replace(/^./u, c => c.toUpperCase());
    return {...info, expected: `${root}/Term/Mod${token}.lean`};
  }
  if (grammar.category === 'tactic') {
    try {
      const tree = compile(`lemma probe : True := by\n  ${grammar.expression}\n`);
      const tactic = [...tree.traverse()].find(n => cls(n) === 'LeanTactic');
      if (!tactic || String(tactic).replace(/\s/g, '') !== grammar.expression.replace(/\s/g, '')) return null;
      const token = tactic.pathToken;
      if (!/^[\p{L}_][\p{L}\p{N}_']*$/u.test(token)) return null;
      return {...info, expected: `${root}/Tactic/${token}.lean`};
    } catch {
      return null;
    }
  }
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
    const printed = String(term).replace(/\s/g, '');
    // Application parsers can print a separated argument list as ordinary
    // arguments. Only relax commas introduced by the ,+ sampler itself.
    if (printed !== grammar.expression.replace(/\s/g, '') &&
        (!grammar.grammar.includes(',+') ||
         printed !== termGrammar(declaration, '_', helpers, ' ').expression.replace(/\s/g, ''))) return info;
    // Keep literal equality syntax distinct from an equivalent joint probability.
    const json = grammarJSON(term.toJSON({ leaves: new Map(), binders: [], syntaxFingerprint: true }));
    const token = json2pathPatterns(json)[0]?.token;
    if (token && /^[\p{L}_][\p{L}\p{N}_']*$/u.test(token))
      info.expected = `${root}/Term/${token}.lean`;
  } catch {
    // Custom surface syntax may have no expression parser yet.
  }
  return info;
}

// For files with elaborators or macro rules, parse just the productions. Use the masked
// lines to locate commands and the original lines to retain quoted tokens.
function productionSource(source, keepDefHeaders = false) {
  if (!/\b(?:elab|elab_rules|macro_rules)\b/.test(source)) return source;
  const lines = source.split('\n');
  const code = blankLeanComments(source, []).split('\n');
  if (!code.some(line => /^\s*(?:(?:scoped|local)\s+)?(?:elab|elab_rules|macro_rules)\b/.test(line))) return source;
  let indent = null;
  return lines.map((line, i) => {
    // Retain declaration locations even if a rule body requires the reduced parser.
    if (keepDefHeaders) {
      const def = code[i].match(/^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|meta|noncomputable|unsafe|partial|nonrec)\s+)*def\s+([\p{L}_][\p{L}\p{N}_'.]*)/u);
      if (def) {
        indent = null;
        return 'def ' + def[1] + ' := sorry';
      }
    }
    if (/^\s*(?:(?:scoped|local)\s+)?(?:syntax|macro|elab)\b/.test(code[i]))
      indent = code[i].search(/\S/);
    else if (indent === null || (code[i].trim() && code[i].search(/\S/) <= indent))
      indent = null;
    if (indent === null) return '';
    return code[i].trim() || line.trimStart().startsWith('"') ? line : '';
  }).join('\n');
}

export function syntaxName(node) {
  for (const arg of node.production?.lhs?.args ?? []) {
    if (cls(arg) !== 'LeanParenthesis') break;
    if (arg.arg?.lhs?.text === 'name') return String(arg.arg.rhs);
  }
}

export function ruleKind(equations) {
  for (const header of equations?.args ?? []) {
    if (cls(header) === 'LeanBar') break;
    const options = cls(header) === 'LeanColon' ? header.lhs : header;
    for (const option of atoms(options))
      if (option?.arg?.lhs?.text === 'kind') return String(option.arg.rhs);
  }
}

// Keep named parser slots intact. Expanding them to sample terms would
// conflate indexed quotations with ordinary identifiers.
export function productionPattern(node) {
  const category = node.production?.rhs?.text;
  if (!['term', 'command'].includes(category)) return;
  const pattern = patternAtoms(atoms(node.production.lhs));
  if (pattern && category === 'command') pattern.shape = 'command|' + pattern.shape;
  return pattern;
}

function patternAtoms(nodes) {
  const slots = [];
  let shape = '';
  for (let i = 0; i < nodes.length; i++) {
    let atom = nodes[i];
    // Match the quotation arm with optional groups omitted.
    if (isHeaderOption(atom) || atom.text === 'noWs' || cls(atom) === 'LeanSyntaxOptional') continue;
    if (['LeanSyntaxMany1', 'LeanSyntaxMany'].includes(cls(atom)) && cls(atom.arg) === 'LeanParenthesis') {
      const inner = patternAtoms(atoms(atom.arg.arg));
      if (!inner) return;
      slots.push(...inner.slots);
      shape += '$[' + inner.shape + ']*';
      continue;
    }
    if (atom.text === 'withoutPosition' && cls(nodes[i + 1]) === 'LeanParenthesis')
      atom = nodes[++i].arg;
    if (isSepBy1(atom, nodes[i + 1])) {
      const pair = separatedItem(nodes[++i]);
      if (!pair) return;
      const {body, separator} = pair;
      if (cls(body) === 'LeanToken' && separator.arg.text.trim() === ',') {
        slots.push(body.text);
        shape += '$,*';
        continue;
      }
      const inner = patternAtoms(atoms(body));
      if (!inner) return;
      slots.push(...inner.slots);
      shape += '$[' + inner.shape + ']' + separator.arg.text.trim() + '*';
      continue;
    }
    if (cls(atom) === 'LeanDoubleQuotes' && !atom.prefix) {
      shape += atom.arg.text.replace(/\s/g, '');
      continue;
    }
    const many = commaSuffix(nodes[i + 1]);
    if (many) i++;
    if (atom.syntaxPrecedence) atom = atom.lhs;
    if (cls(atom) !== 'LeanToken') return;
    slots.push(atom.text);
    shape += many ? '$,*' : '$';
  }
  if (shape.replace(/\$,?\*?/g, '')) return {shape, slots};
}

function* ruleQuotations(assignment) {
  // Inline macro_rules | `(...) => ... has a direct arrow with a leading bar.
  if (cls(assignment) === 'LeanRightarrow') {
    const lhs = assignment.lhs;
    yield cls(lhs) === 'LeanCond' ? lhs.rhs : lhs;
  } else {
    for (const arm of assignment?.args ?? [])
      if (cls(arm) === 'LeanBar') yield arm.arg?.lhs;
  }
}

function quotationMatches(lhs, patterns) {
  const quote = String(lhs);
  if (!quote.startsWith('`(') || !quote.endsWith(')')) return [];
  const named = quote.match(/^`\(\s*([\p{L}_][\p{L}\p{N}_'.]*)\s*\|/u);
  if (named && named[1] !== 'command') return patterns.filter(p => p.name === named[1]);
  const slots = [];
  const shape = quote.slice(2, -1).replace(/\$[\p{L}_][\p{L}\p{N}_'₀-₉]*(?::([\p{L}_][\p{L}\p{N}_'.]*))?/gu,
    (_, category) => { slots.push(category); return '$'; }).replace(/\s/g, '');
  return patterns.filter(p => p.shape === shape && p.slots.length === slots.length &&
    slots.every((category, i) => !category || category === p.slots[i]));
}

function readModule(name) {
  try {
    return fs.readFileSync(path.join(REPO_ROOT, moduleStem(name) + '.lean'), 'utf8');
  } catch (error) {
    if (error.code !== 'ENOENT' && error.code !== 'ENOTDIR') throw error;
  }
}

// Keep handled declarations in the candidate set so an ambiguous quotation
// cannot be attributed to the only unhandled overload.
function importedProductions(source, read) {
  const seen = new Set(), result = [];
  function visit(name) {
    if (seen.has(name)) return;
    seen.add(name);
    const text = read(name);
    if (!text) return;
    const { imports, legacy } = moduleHeader(text);
    for (const entry of imports) if (legacy || entry.public) visit(entry.module);
    if (!/^\s*(?:scoped\s+)?syntax\b/m.test(text)) return;
    let tree;
    try { tree = compile(text); } catch { return; }
    const declarations = [];
    for (let node of tree.args) {
      while (node.localCommand) node = node.localCommand;
      if (cls(node) === 'LeanSyntax' && !node.isNamedParser) {
        const pattern = productionPattern(node);
        if (pattern) declarations.push({ ...pattern, name: syntaxName(node),
          file: moduleStem(name) + '.lean', line: node.line });
      } else if (['LeanElabRules', 'LeanMacroRules'].includes(cls(node))) {
        const kind = ruleKind(node.assignment);
        if (kind) {
          for (const decl of declarations) if (decl.name === kind) decl.handled = true;
        } else {
          for (const lhs of ruleQuotations(node.assignment))
            for (const decl of quotationMatches(lhs, declarations)) decl.handled = true;
        }
      }
    }
    result.push(...declarations);
  }
  for (const entry of moduleHeader(source).imports) visit(entry.module);
  return result;
}

const ruleScope = () => ({ names: new Map(), patterns: [] });


export function syntaxGrammars(source, file = '') {
  let rulesParsed = true;
  const inSyntax = file && path.relative(REPO_ROOT, path.resolve(file)).split(path.sep)[0] === 'Syntax';
  let tree;
  try {
    tree = compileSyntax(source, inSyntax ? compileForDefPath : compile);
  } catch (error) {
    // Classification can still use the production when a body is unsupported.
    // Never use this reduced tree for editing.
    const reduced = productionSource(source, inSyntax);
    if (source === reduced) throw error;
    tree = compileSyntax(reduced);
    rulesParsed = false;
  }
  const entries = [];
  const lines = source.split(/\r?\n/);
  const modules = new Map();
  function read(name) {
    if (!modules.has(name)) modules.set(name, readModule(name));
    return modules.get(name);
  }
  const helpers = helperScope(() => source, tree, read);
  let imported;
  const scopes = [ruleScope()];
  const consecutive = new Map();
  const missing = new Set();
  const parserCategories = new Set();
  let previousSyntax;
  let adjacent = new Set();
  for (const command of tree.args) {
    let node = command;
    while (node.localCommand) node = node.localCommand;
    const type = cls(node);
    if (type === 'LeanArgsSpaceSeparated' && node.args[0]?.text === 'declare_syntax_cat' && node.args[1]?.text)
      parserCategories.add(node.args[1].text);
    if (['LeanCaret', 'LeanLineComment', 'LeanBlockComment', 'LeanDocString'].includes(type)) continue;
    const previousSyntaxEntry = previousSyntax;
    if (type !== 'LeanSyntax' || node.isNamedParser) previousSyntax = undefined;
    if (type === 'LeanSection' || type === 'LeanNamespace') scopes.push(ruleScope());
    if (type === 'LeanEnd' && scopes.length > 1) scopes.pop();
    const local = scopes.at(-1);
    const previous = adjacent;
    adjacent = new Set();
    if (inSyntax && type === 'LeanDef') {
      const line = node.firstToken()?.line ?? node.line;
      const handler = node.attribute?.args?.flatMap(group => group.args.flatMap(
        attr => cls(attr) === 'LeanArgsCommaSeparated' ? attr.args : [attr]
      )).find(attr => attr.args?.[0]?.text === 'term_elab');
      const advice = handler
        ? 'Please express this term elaborator using elab_rules'
        : 'Please move def declarations out of the Syntax/ folder using defMove.js';
      entries.push({line, def: defSignature(node)?.name, warnings: [
        `warning:${line}: [syntax-def] ${advice}`,
      ]});
    } else if (node.isNamedParser) {
      const name = node.assignment.lhs.text;
      const body = expandAtoms(atoms(node.assignment.rhs), helpers);
      helpers.set(name, body);
      entries.push({ line: node.line, namedParser: name, grammar: grammarText(body) });
    } else if (['LeanSyntax', 'LeanMacro'].includes(cls(node))) {
      entries.push({ line: node.line, ...(syntaxPath(node, helpers) ?? { unsupported: true }),
        ...declarationWarnings(node, undefined, laurentNotationWarnings(node)) });
      if (type === 'LeanSyntax') {
        const entry = entries.at(-1);
        if (parserCategories.has(node.production?.rhs?.text)) {
          previousSyntax = undefined;
          continue;
        }
        if (previousSyntax) consecutive.set(previousSyntax, entry.line);
        previousSyntax = entry;
        if (rulesParsed && node.production) missing.add(entry);
        adjacent.add(entry);
        const name = syntaxName(node);
        if (name) local.names.set(name, entry);
        const pattern = productionPattern(node);
        if (pattern) local.patterns.push({...pattern, name, entry});
      }
    } else if (['LeanMacroRules', 'LeanElabRules'].includes(type)) {
      const equations = node.assignment;
      const kind = ruleKind(equations);
      const remote = new Set();
      function checkImported(matches) {
        if (matches.length === 1 && !matches[0].handled) remote.add(matches[0]);
      }
      if (kind) {
        if (local.names.has(kind)) adjacent.add(local.names.get(kind));
        else if (type === 'LeanElabRules')
          checkImported((imported ??= importedProductions(source, read)).filter(p => p.name === kind));
      } else if (type === 'LeanMacroRules' || /^:\s*term\b/.test(String(equations?.args[0]))) {
        for (const lhs of ruleQuotations(equations)) {
          imported ??= importedProductions(source, read);
          const matches = quotationMatches(lhs, [...local.patterns, ...imported]);
          if (matches.length !== 1) continue;
          if (matches[0].entry) adjacent.add(matches[0].entry);
          else if (type === 'LeanElabRules') checkImported(matches);
        }
      }
      // Anonymous rules can use unsupported patterns or non-term categories.
      if (!kind && !adjacent.size && !remote.size && previousSyntaxEntry)
        adjacent.add(previousSyntaxEntry);
      for (const owner of adjacent) {
        missing.delete(owner);
        consecutive.delete(owner);
        if (previous.has(owner)) continue;
        const label = kind ?? owner.expression ?? 'declaration';
        (owner.warnings ??= []).push(`warning:${owner.line}: [syntax-rule-grouping] syntax ${label} is separated from its ${node.func} at line ${node.line}`);
      }
      if (remote.size) {
        const location = file ? file + ':' + node.line : 'line ' + node.line;
        entries.push({line: node.line, rule: node.func, warnings: [...remote].map(decl =>
          `warning:${node.line}: [syntax-rule-grouping] ${node.func} at ${location} matches syntax at ${decl.file}:${decl.line} in a separate module`)});
      }
      const entry = adjacent.values().next().value ?? entries.at(-1);
      const warnings = entry?.warnings ?? [];
      pathBodyWarnings(node, warnings);
      if (!entry) {
        if (warnings.length) entries.push({line: node.line, rule: node.func, warnings});
        continue;
      }
      if (warnings.length) entry.warnings = warnings;
    }
  }
  // Prefer the specific handler location when a later rule was identified.
  for (const entry of missing) {
    if (!consecutive.has(entry))
      (entry.warnings ??= []).push(`warning:${entry.line}: [syntax-missing-rules] This syntax is missing its elab_rules or macro_rules`);
  }
  for (const [entry, next] of consecutive)
    (entry.warnings ??= []).push(`warning:${entry.line}: [syntax-rule-grouping] another syntax declaration follows at line ${next} without intervening macro_rules or elab_rules`);
  // Report file-level diagnostics once, retaining the CLI's array format.
  if (entries.length) for (const check of [headerSpacing, openHeader]) check({
    tree,
    P: {raw:lines},
    warn(rule, line, col, message) {
      (entries[0].warnings ??= []).push(`warning:${line}: [${rule}] ${message}`);
    },
  });
  return entries;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const file = process.argv[2];
  if (!file) throw new Error('Usage: node scripts/syntaxPath.js <file.lean>');
  console.log(JSON.stringify(syntaxGrammars(fs.readFileSync(file, 'utf8'), file), null, 2));
}
