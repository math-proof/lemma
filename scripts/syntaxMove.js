/**
 * node scripts/syntaxMove.js [--syntax name|@line] [--to Syntax/Term/X.lean]
 *   [--dry-run] Syntax/Source.lean
 * node scripts/syntaxMove.js [--dry-run] Macro/Source.lean
 *
 * Redirect callers and retire an import-only source. Move only top-level
 * productions with a self-contained header and unambiguous macro ownership.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { pathToFileURL } from 'node:url';
import { parseArgs } from 'node:util';
import { compile } from '../server/parser/lean.js';
import { REPO_ROOT } from '../server/lean/modulePath.js';
import { cls } from './lemmaSection.js';
import { syntaxPath } from './syntaxPath.js';
import { precedingDocLine, nextSiblingLine, extractDefBlock, expandImportOnlyModule, isImportOnly } from './defMove.js';
import { applyExtraction } from './lemmaMove.js';
import { minimizeImportsCompiled, importEntries } from './prune_import.js';

function nameOf(node) {
  for (const arg of node.production?.lhs?.args ?? []) {
    if (cls(arg) !== 'LeanParenthesis') break;
    if (arg.arg?.lhs?.text === 'name') return String(arg.arg.rhs);
  }
}

// Match only the quotation on the left of =>. An auxiliary rule can wrap
// the production inside an ascription or another pattern.
function containsPattern(node, pattern) {
  if (!node) return false;
  if (String(node).replace(/\$[\p{L}_][\p{L}\p{N}_'₀-₉]*/gu, '_').replace(/\s/g, '') === pattern)
    return true;
  return node.args?.some(child => containsPattern(child, pattern)) ?? false;
}

function belongs(rule, name, pattern) {
  const equations = rule.args.find(n => cls(n) === 'LeanDeclarationEquations');
  const kind = equations?.args.find(n => n?.arg?.lhs?.text === 'kind');
  if (kind) return String(kind.arg.rhs) === name;
  const arms = equations?.args.filter(n => cls(n) === 'LeanBar') ?? [];
  if (!pattern || pattern === '_' || !arms.length) throw new Error('Cannot associate macro_rules at line ' + rule.line);
  const matches = arms.map(arm => containsPattern(arm.arg?.lhs, pattern));
  if (matches.some(Boolean) && !matches.every(Boolean))
    throw new Error('Mixed macro_rules at line ' + rule.line);
  return matches.every(Boolean);
}

const trivia = new Set(['LeanCaret', 'LeanDocString', 'LeanLineComment', 'LeanBlockComment']);
const isProduction = node => ['LeanSyntax', 'LeanMacro'].includes(cls(node));

export function planSyntaxMove(source, { syntax, to } = {}) {
  const { args } = compile(source);
  const lines = source.split('\n');
  const declarations = args.filter(isProduction);
  const selected = declarations.filter(n => !syntax || syntax === nameOf(n) || syntax === '@' + n.line);
  if (selected.length !== 1) throw new Error('Select exactly one syntax or macro with --syntax name or @line');
  const decl = selected[0];
  const macro = cls(decl) === 'LeanMacro';
  const root = macro ? 'Macro' : 'Syntax';
  if (macro && !decl.production) throw new Error('Cannot isolate macro production and expansion');
  const name = nameOf(decl);
  if (name && declarations.some(n => n !== decl && nameOf(n) === name))
    throw new Error('Duplicate syntax name: ' + name);
  const info = syntaxPath(decl);
  const target = to ?? info?.expected;
  if (!target) throw new Error(`No canonical path for this grammar. Supply --to ${root}/Term/Name.lean`);
  if (!target.startsWith(root + '/') || !/^(?:[\p{L}_][\p{L}\p{N}_']*\/)+[\p{L}_][\p{L}\p{N}_']*\.lean$/u.test(target))
    throw new Error(`Invalid ${root} destination`);
  const module = target.slice(0, -5).replaceAll('/', '.');
  const pattern = info?.expression.replace(/\s/g, '');
  const header = [];
  const ranges = [];
  const macroLines = [];
  for (const [i, node] of args.entries()) {
    const kind = cls(node);
    if (trivia.has(kind)) continue;
    const line = lines[node.line - 1]?.trim();
    if (kind === 'LeanImport' || line === 'module' || kind === 'LeanSection' ||
        /^open\s/.test(line)) {
      if (node.line < decl.line) header.push(node);
      else if (kind !== 'LeanImport') throw new Error('Scope changes after syntax are unsupported');
      continue;
    }
    if (isProduction(node) && node !== decl) continue;
    if (kind === 'LeanMacroRules') {
      if (!belongs(node, name, pattern)) continue;
      if (node.line < decl.line) throw new Error('Rule precedes declaration');
      macroLines.push(node.line);
    } else if (node !== decl) {
      throw new Error(`Review dependent command at line ${node.line} (${kind}) before moving`);
    }
    ranges.push(extractDefBlock(source, node.line, precedingDocLine(args, i), nextSiblingLine(args, i, lines)));
  }
  if (!macro && !macroLines.length && args.some(n => cls(n) === 'LeanMacroRules'))
    throw new Error('No matching macro_rules found');
  const imports = header.filter(n => cls(n) === 'LeanImport');
  const isModule = header.some(n => lines[n.line - 1].trim() === 'module');
  const afterImports = imports.at(-1)?.line ?? (isModule ? header.find(n => lines[n.line - 1].trim() === 'module').line : 0);
  if (pattern && declarations.some(n => n !== decl && syntaxPath(n)?.expression.replace(/\s/g, '') === pattern))
    throw new Error('Ambiguous syntax production');
  const remaining = [...lines];
  for (const { startIdx, endIdx } of [...ranges].reverse()) remaining.splice(startIdx, endIdx - startIdx);
  const onlyFamily = declarations.length === 1 && macroLines.length === args.filter(n => cls(n) === 'LeanMacroRules').length;
  const first = args.find(n => isProduction(n) || cls(n) === 'LeanMacroRules');
  const preambleEnd = precedingDocLine(args, args.indexOf(first)) ?? first.line;
  const preamble = lines.slice(0, preambleEnd - 1).join('\n').trimEnd();
  let body = ranges[0].block;
  for (let i = 1; i < ranges.length; i++) {
    const gap = lines.slice(ranges[i - 1].endIdx, ranges[i].startIdx);
    body += (gap.every(line => !line.trim()) ? '\n'.repeat(gap.length + 1) : '\n\n') + ranges[i].block;
  }
  const targetSource = onlyFamily ? source : [preamble, body].filter(Boolean).join('\n\n') + '\n';
  const bridge = (isModule ? 'public ' : '') + 'import ' + module;
  remaining.splice(afterImports, 0, bridge);
  const updated = onlyFamily
    ? (isModule ? 'module\n' : '') + bridge + '\n'
    : remaining.join('\n');
  return { target, module, name, line: decl.line, macroLines, targetSource, updated };
}

export function moveSyntax(file, options = {}) {
  const abs = path.resolve(file);
  const rel = path.relative(REPO_ROOT, abs).split(path.sep).join('/');
  if (!/^(Syntax|Macro)\/.*\.lean$/.test(rel)) throw new Error('Expected a Syntax/ or Macro/ Lean source');
  const source = fs.readFileSync(abs, 'utf8');
  const oldModule = rel.slice(0, -5).replaceAll('/', '.');
  // Allow the same command to finish a previous move that left a re-export.
  const bridge = !options.syntax && !options.to && /^\s*module\s+public import ((?:Syntax|Macro)\.[\p{L}\p{N}_']+(?:\.[\p{L}\p{N}_']+)*)\s*$/u.exec(source);
  const { targetSource, updated, ...report } = bridge
    ? { module: bridge[1], target: bridge[1].replaceAll('.', '/') + '.lean', updated: source }
    : planSyntaxMove(source, options);
  const dest = path.join(REPO_ROOT, report.target);
  if (bridge) {
    if (abs === dest || !fs.existsSync(dest) || !fs.statSync(dest).isFile())
      throw new Error('Missing or circular re-export: ' + report.target);
  } else if (fs.existsSync(dest)) throw new Error('Destination already exists: ' + report.target);
  const retire = isImportOnly(updated);
  const destination = bridge ? null : minimizeImportsCompiled(targetSource, { module: report.module }).source;
  // When the entire family moves, the old bridge must still expose imports
  // dropped from the destination to callers of the original module.
  const retained = new Set(importEntries(destination ?? '').map(e => e.line));
  const extra = !bridge && retire ? importEntries(source).filter(e => !retained.has(e.line)) : [];
  const expansion = updated + extra.map(e => e.line + '\n').join('');
  const callers = retire ? expandImportOnlyModule(oldModule, expansion) : [];
  if (!callers || callers.some(c => c.abs === dest))
    throw new Error('Cannot safely redirect all callers of ' + oldModule);
  if (!options.dryRun) {
    const changes = new Map();
    const expected = new Map([[abs, source]]);
    if (!bridge) {
      changes.set(dest, destination);
      expected.set(dest, null);
    }
    for (const caller of callers) {
      changes.set(caller.abs, caller.updated);
      expected.set(caller.abs, caller.original);
    }
    // Include the source in the transaction so a failed build restores it.
    changes.set(abs, updated);
    applyExtraction(changes, () => {
      if (retire) fs.unlinkSync(abs);
      const result = spawnSync('lake', ['build', report.module, ...(retire ? [] : [oldModule])], {
        cwd: REPO_ROOT, stdio: 'inherit', env: { ...process.env, LEAN_NUM_THREADS: '2' },
      });
      if (result.error || result.status !== 0) throw result.error ?? new Error('Build failed, restored sources');
    }, expected);
  }
  return { source: rel, ...report, retire, callers: callers.map(c => c.file), dryRun: !!options.dryRun,
    ...(destination !== null && { imports: importEntries(destination).map(e => e.module) }) };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    const { values, positionals } = parseArgs({ allowPositionals: true, options: {
      syntax: { type: 'string' }, to: { type: 'string' }, 'dry-run': { type: 'boolean' },
    } });
    if (positionals.length !== 1) throw new Error('Expected one Syntax or Macro file');
    console.log(JSON.stringify(moveSyntax(positionals[0], { ...values, dryRun: values['dry-run'] }), null, 2));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
