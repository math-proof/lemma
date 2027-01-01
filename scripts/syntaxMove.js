/**
 * node scripts/syntaxMove.js [--syntax name|@line] [--to Syntax/Term/X.lean]
 *   [--dry-run] Syntax/Source.lean
 * node scripts/syntaxMove.js [--dry-run] Macro/Source.lean
 * node scripts/syntaxMove.js --whole-module [--dry-run] Macro/Source.lean
 *   Preserve the entire module, including import-only files, at Syntax/Macro/Source.lean.
 *
 * Without a selector, move all productions sharing a canonical destination.
 * Keep the source order of their rules, scoped commands and unexpanders.
 * Retire import-only sources and propagate their imports to direct callers.
 * Trailing app_unexpander, app_delab and delab definitions stay in the
 * source for defMove. Use --to to group a flat block with mixed paths.
 * Macro destinations retain their imports for name resolution in quotations.
 */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { pathToFileURL } from 'node:url';
import { parseArgs } from 'node:util';
import { compile } from '../server/parser/lean.js';
import { REPO_ROOT } from '../server/lean/modulePath.js';
import { cls } from './lemmaSection.js';
import { syntaxPath, termGrammar, syntaxName as nameOf, ruleKind, productionPattern, macroRoot,
  compileSyntax, isInlineElab, elabRoot } from './syntaxPath.js';
import { unwrappedCommand } from './defPath.js';
import { precedingDocLine, nextSiblingLine, extractDefBlock, expandImportOnlyModule, isImportOnly, normalizeModuleHeader, lakeModuleTarget } from './defMove.js';
import { applyExtraction } from './lemmaMove.js';
import { minimizeImportsCompiled, importEntries, moduleHeader } from './prune_import.js';

// Match only the quotation on the left of =>. An auxiliary rule can wrap
// the production inside an ascription or another pattern.
// Anti-quotations represent grammar holes. A literal "_" is a different
// token even when the classifier renders both productions as _[:, _].
const rulePattern = decl => decl.production?.rhs?.text === 'command'
  ? productionPattern(decl)?.shape : termGrammar(decl, '$')?.expression.replace(/\s/g, '');
const isRule = node => ['LeanMacroRules', 'LeanElabRules'].includes(cls(node));

function containsPattern(node, pattern) {
  if (!node) return false;
  if (String(node).replace(/\$[\p{L}_][\p{L}\p{N}_'₀-₉]*(?:\s*:\s*(?:binderIdent|ident|term|str)\b)?/gu, '$').replace(/\s/g, '') === pattern)
    return true;
  return node.args?.some(child => containsPattern(child, pattern)) ?? false;
}

function belongs(rule, name, pattern) {
  const equations = rule.args.find(n => cls(n) === 'LeanDeclarationEquations');
  const kind = ruleKind(equations);
  if (kind) return kind === name;
  const arms = equations?.args.filter(n => cls(n) === 'LeanBar') ?? [];
  if (!pattern || pattern === '$' || !arms.length) throw new Error('Cannot associate ' + rule.func + ' at line ' + rule.line);
  const matches = arms.map(arm => containsPattern(arm.arg?.lhs, pattern));
  if (matches.some(Boolean) && !matches.every(Boolean))
    throw new Error('Mixed ' + rule.func + ' at line ' + rule.line);
  return matches.every(Boolean);
}

const trivia = new Set(['LeanCaret', 'LeanDocString', 'LeanLineComment', 'LeanBlockComment']);
const isProduction = node => ['LeanSyntax', 'LeanMacro'].includes(cls(node));

const isPrinter = node => cls(node) === 'LeanDef' && /^@\[(?:app_unexpander|app_delab|delab)\s/.test(String(node.attribute));

export function planSyntaxMove(source, { syntax, to } = {}) {
  const { args } = compileSyntax(source);
  const lines = source.split('\n');
  // A non-public meta import can parse as LeanArgsSpaceSeparated. Accept
  // only complete import commands identified by the module header scanner.
  const { imports, insertAt, legacy } = moduleHeader(source);
  const importLines = new Set(imports.map(i => source.slice(0, i.start).split('\n').length));
  const isImport = node => cls(node) === 'LeanImport' ||
    (cls(node) === 'LeanArgsSpaceSeparated' && node.height === 1 && importLines.has(node.line));
  const afterImports = insertAt ? source.slice(0, insertAt).split('\n').length : 0;
  const declarations = args.map(unwrappedCommand).filter(isProduction);
  const selected = declarations.filter(n => !syntax || syntax === nameOf(n) || syntax === '@' + n.line);
  if (!selected.length || (syntax && selected.length !== 1))
    throw new Error('Select exactly one syntax or macro with --syntax name or @line');
  const grouped = selected.length > 1;
  const decl = selected[0];
  const inline = isInlineElab(decl);
  const macro = !inline && cls(decl) === 'LeanMacro';
  const root = inline ? elabRoot : macro ? macroRoot : 'Syntax';
  const info = syntaxPath(decl);
  if (macro && !decl.production && info?.category !== 'command')
    throw new Error('Cannot isolate macro production and expansion');
  const name = nameOf(decl);
  if (name && declarations.some(n => n !== decl && nameOf(n) === name))
    throw new Error('Duplicate syntax name: ' + name);
  const splitPrinters = !syntax && args.some(command =>
    command.line > selected.at(-1).line && isPrinter(unwrappedCommand(command)));
  if (splitPrinters && selected.some(n => cls(n) !== 'LeanSyntax' || n.isNamedParser))
    throw new Error('Separating pretty-printers requires ordinary syntax declarations');
  if (grouped && !(splitPrinters && to)) {
    const paths = selected.map(n => syntaxPath(n)?.expected);
    if (!paths[0] || paths.some(p => p !== paths[0])) {
      const choices = selected.map((n,i) => `${nameOf(n) ?? '@' + n.line} → ${paths[i] ?? 'unknown'}`);
      throw new Error('Mixed or unknown canonical destinations: ' + choices.join(', ') +
        '. Select exactly one syntax or macro with --syntax name or @line');
    }
  }
  const target = to ?? info?.expected;
  if (!target) throw new Error(`No canonical path for this grammar. Supply --to ${root}/Term/Name.lean`);
  if (!target.startsWith(root + '/') || (!macro && target.startsWith(macroRoot + '/')) ||
      !/^(?:[\p{L}_][\p{L}\p{N}_']*\/)+[\p{L}_][\p{L}\p{N}_']*\.lean$/u.test(target))
    throw new Error(`Invalid ${macro ? 'Macro' : 'Syntax'} destination: expected ${root}/`);
  const module = target.slice(0, -5).replaceAll('/', '.');
  if (splitPrinters) {
    let headerEnd = 0;
    const macroLines = [], elabLines = [], unexpanderLines = [];
    let end;
    // A deep do block can terminate the parser before the next local open.
    // Validate any unconsumed suffix separately before accepting the split.
    function* commands() {
      let offset = 0, nodes = args;
      while (offset < lines.length) {
        let next = offset;
        for (const command of nodes) {
          yield {command, offset};
          next = Math.max(next, offset + command.line - 1 + command.height);
        }
        if (next <= offset) throw new Error('Incomplete syntax parse at line ' + (offset + 1));
        offset = next;
        const rest = lines.slice(offset).join('\n');
        if (!rest.trim()) break;
        if (!unexpanderLines.length) throw new Error('Incomplete syntax block at line ' + (offset + 1));
        nodes = compile(rest).args;
      }
    }
    for (const {command, offset} of commands()) {
      const node = unwrappedCommand(command);
      const kind = cls(node);
      if (trivia.has(kind)) continue;
      if (offset + command.line < decl.line) {
        if (isImport(command) || (cls(command) === 'LeanOpen' && !command.localCommand) ||
            (kind === 'LeanToken' && node.text === 'module') ||
            (kind === 'LeanSection' && /^public (?:meta )?section$/.test(String(node)))) {
          headerEnd = command.line - 1 + command.height;
          continue;
        }
      } else if (isPrinter(node)) {
        unexpanderLines.push(offset + node.line);
        continue;
      } else if (!unexpanderLines.length) {
        if (selected.includes(command)) continue;
        if (isRule(node)) {
          (kind === 'LeanMacroRules' ? macroLines : elabLines).push(node.line);
          end = command.line - 1 + command.height;
          continue;
        }
      }
      throw new Error(`Cannot separate command at line ${offset + command.line} (${kind}) safely`);
    }
    if (!unexpanderLines.length || !end || end < selected.at(-1).line || end >= unexpanderLines[0])
      throw new Error('Expected a syntax and rule block followed by pretty-printer definitions');
    const header = lines.slice(0, headerEnd);
    header.splice(afterImports, 0, (legacy ? '' : 'public ') + 'import ' + module);
    return { target, module, declarations: selected.map(n => ({name:nameOf(n), line:n.line})),
      macroLines, elabLines, unexpanderLines,
      targetSource: normalizeModuleHeader(lines.slice(0, end).join('\n') + '\n'),
      updated: normalizeModuleHeader(header.join('\n')).trimEnd() + '\n\n\n' + lines.slice(end).join('\n').trimStart() };
  }
  if (grouped) {
    // No extraction is necessary. Preserve even shared rules and unexpanders
    // in place, and reject unrelated declarations instead of relocating them.
    const macroLines = [], elabLines = [];
    for (const command of args) {
      const node = unwrappedCommand(command);
      const kind = cls(node);
      if (isRule(node)) (kind === 'LeanMacroRules' ? macroLines : elabLines).push(node.line);
      else if (!trivia.has(kind) && !isProduction(node) &&
          !isImport(node) && !['LeanSection','LeanOpen','LeanNamespace','LeanEnd'].includes(kind) &&
          !(kind === 'LeanToken' && node.text === 'module') &&
          !(kind === 'LeanDef' && /@\[app_unexpander\b/.test(String(node))))
        throw new Error(`Review dependent command at line ${node.line} (${kind}) before moving`);
    }
    const prefix = args.some(n => cls(n) === 'LeanToken' && n.text === 'module') ? 'module\npublic ' : '';
    return { target, module, declarations: selected.map(n => ({name:nameOf(n), line:n.line})),
      macroLines, elabLines, targetSource:normalizeModuleHeader(source), updated:prefix + 'import ' + module + '\n' };
  }
  const pattern = rulePattern(decl);
  const ranges = [];
  const macroLines = [];
  const elabLines = [];
  const namespaces = [];
  let closed = 0, retained = false;
  for (const [i, command] of args.entries()) {
    const node = unwrappedCommand(command);
    const kind = cls(node);
    if (trivia.has(kind)) continue;
    const line = lines[node.line - 1]?.trim();
    if (kind === 'LeanNamespace' && !ranges.length && !args.slice(0,i).some(isProduction)) {
      namespaces.push(line.slice('namespace '.length).trim());
      continue;
    }
    if (kind === 'LeanEnd' && ranges.length && closed < namespaces.length) {
      closed++;
      continue;
    }
    if (closed) throw new Error('Additional commands after namespace end require review');
    if (isPrinter(node)) {
      retained = true;
      continue;
    }
    if (isImport(node) || line === 'module' || kind === 'LeanSection' ||
        /^open\s/.test(line)) {
      if (node.line >= decl.line && !isImport(node)) throw new Error('Scope changes after syntax are unsupported');
      continue;
    }
    if (isProduction(node) && node !== decl) continue;
    if (isRule(node)) {
      if (inline || !belongs(node, name, pattern)) continue;
      if (node.line < decl.line) throw new Error('Rule precedes declaration');
      (kind === 'LeanMacroRules' ? macroLines : elabLines).push(node.line);
    } else if (node !== decl) {
      throw new Error(`Review dependent command at line ${node.line} (${kind}) before moving`);
    }
    const range = extractDefBlock(source, command.line, precedingDocLine(args, i), nextSiblingLine(args, i, lines));
    if (isRule(node)) {
      while (range.startIdx > 0 && /^\s*--/.test(lines[range.startIdx - 1])) range.startIdx--;
      range.block = lines.slice(range.startIdx, range.endIdx).join('\n');
    }
    ranges.push(range);
  }
  const ruleCount = args.filter(n => isRule(unwrappedCommand(n))).length;
  const matched = macroLines.length + elabLines.length;
  if (!macro && !inline && !matched && ruleCount) throw new Error('No matching macro_rules or elab_rules found');
  const isModule = !legacy;
  if (!inline && pattern && declarations.some(n => n !== decl && rulePattern(n) === pattern))
    throw new Error('Ambiguous syntax production');
  const remaining = [...lines];
  for (const { startIdx, endIdx } of [...ranges].reverse()) remaining.splice(startIdx, endIdx - startIdx);
  const onlyFamily = !retained && declarations.length === 1 && matched === ruleCount;
  const first = args.find(n => isProduction(unwrappedCommand(n)) || isRule(unwrappedCommand(n)));
  const preambleEnd = precedingDocLine(args, args.indexOf(first)) ?? first.line;
  const preamble = lines.slice(0, preambleEnd - 1).join('\n').trimEnd();
  let body = ranges[0].block;
  for (let i = 1; i < ranges.length; i++) {
    const gap = lines.slice(ranges[i - 1].endIdx, ranges[i].startIdx);
    body += (gap.every(line => !line.trim()) ? '\n'.repeat(gap.length + 1) : '\n\n') + ranges[i].block;
  }
  const ends = namespaces.reverse().map(name => 'end ' + name).join('\n');
  let targetSource = normalizeModuleHeader(onlyFamily ? source : [preamble, body, ends].filter(Boolean).join('\n\n') + '\n');
  const bridge = (isModule ? 'public ' : '') + 'import ' + module;
  const existing = imports.find(i => i.module === module);
  if (inline && existing) {
    if (existing.command.trim() !== bridge) throw Error('Review existing import modifiers for ' + module);
    const entry = moduleHeader(targetSource).imports.find(i => i.module === module);
    targetSource = normalizeModuleHeader(targetSource.slice(0, entry.start) +
      targetSource.slice(entry.start + entry.command.length).replace(/^\r?\n/, ''));
  } else remaining.splice(afterImports, 0, bridge);
  const updated = onlyFamily
    ? (isModule ? 'module\n' : '') + bridge + '\n'
    : remaining.join('\n');
  return { target, module, name, line:decl.line, macroLines, elabLines, targetSource, updated };
}

export function syntaxDestination(source, { module, macroLines }) {
  // A quotation can compile with an unresolved identifier. Only expanding it
  // in a caller exposes the lost binding, so a compile probe cannot safely
  // remove imports from either inline macros or macro_rules.
  if (macroLines.length || /^(?:(?:Syntax\.)?Macro|Syntax\.Elab)\./.test(module)) return normalizeModuleHeader(source);
  return normalizeModuleHeader(minimizeImportsCompiled(source, { module }).source);
}

export function renameMacroImports(source, from, to) {
  const { imports } = moduleHeader(source);
  let updated = source;
  for (const entry of imports.reverse()) {
    if (entry.module !== from) continue;
    const end = entry.start + entry.command.length;
    updated = updated.slice(0, end - from.length) + to + updated.slice(end);
  }
  return updated;
}

function macroCallers(from, to) {
  const result = spawnSync('git', ['grep', '--untracked', '-l', '-z', '-F', '-e', from,
    '--', '*.lean', ':(exclude)*.echo.lean'], { cwd: REPO_ROOT, encoding: 'utf8', maxBuffer: 20 * 1024 * 1024 });
  if (result.error || ![0, 1].includes(result.status))
    throw result.error ?? Error('Cannot find importers: ' + result.stderr);
  const callers = [];
  for (const file of result.stdout.split('\0').filter(Boolean)) {
    const abs = path.join(REPO_ROOT, file);
    if (fs.lstatSync(abs).isSymbolicLink()) throw Error('Review symlink: ' + file);
    const original = fs.readFileSync(abs, 'utf8');
    const updated = renameMacroImports(original, from, to);
    if (updated !== original) callers.push({file, abs, original, updated, module: lakeModuleTarget(file)});
  }
  return callers;
}

export function planMacroModule(rel, source) {
  if (!/^Macro\/(?:[\p{L}_][\p{L}\p{N}_']*\/)*[\p{L}_][\p{L}\p{N}_']*\.lean$/u.test(rel))
    throw Error('Expected a legacy Macro/ module');
  const target = 'Syntax/' + rel;
  return { target, module: lakeModuleTarget(target), targetSource: source, updated: '' };
}

// Only append to a flat family with the same imports and lexical context.
// In particular, never append past a namespace end or a different open.
export function appendElab(previous, incoming, target) {
  function split(text) {
    const {args} = compileSyntax(text);
    const i = args.findIndex(n => isInlineElab(unwrappedCommand(n)));
    if (i < 0 || args.slice(i).some(n => !trivia.has(cls(n)) &&
        (!isInlineElab(unwrappedCommand(n)) || syntaxPath(unwrappedCommand(n))?.expected !== target)))
      throw Error('Review nonmatching destination commands in ' + target);
    const line = precedingDocLine(args, i) ?? args[i].line;
    const lines = text.split('\n');
    return {header:lines.slice(0, line - 1).join('\n').trimEnd(), body:lines.slice(line - 1).join('\n')};
  }
  const a = split(previous), b = split(incoming);
  if (a.header !== b.header || a.body.includes(b.body.trim()))
    throw Error('Review destination scope or duplicate elaborator in ' + target);
  return previous.trimEnd() + '\n\n' + b.body;
}

export function moveSyntax(file, options = {}) {
  const abs = path.resolve(file);
  const rel = path.relative(REPO_ROOT, abs).split(path.sep).join('/');
  if (!/^(Syntax|Macro)\/.*\.lean$/.test(rel) && !(options.dryRun && /^tmp\/.*\.lean$/.test(rel)))
    throw new Error('Expected a Syntax/ or Macro/ Lean source');
  const source = fs.readFileSync(abs, 'utf8');
  const oldModule = lakeModuleTarget(rel);
  const whole = options['whole-module'];
  if (whole && (!rel.startsWith('Macro/') || options.syntax || options.to || rel.endsWith('.echo.lean') ||
      fs.realpathSync(abs) !== abs))
    throw Error('--whole-module requires a legacy Macro/ source without --syntax or --to');
  // Allow the same command to finish a previous move that left a re-export.
  const bridge = !whole && !options.syntax && !options.to && /^\s*module\s+public import ((?:Syntax|Macro)\.[\p{L}\p{N}_']+(?:\.[\p{L}\p{N}_']+)*)\s*$/u.exec(source);
  const { targetSource, updated, ...report } = whole
    ? planMacroModule(rel, source)
    : bridge
    ? { module: bridge[1], target: bridge[1].replaceAll('.', '/') + '.lean', updated: source }
    : planSyntaxMove(source, options);
  const dest = path.join(REPO_ROOT, report.target);
  let previous = null;
  if (bridge) {
    if (abs === dest || !fs.existsSync(dest) || !fs.statSync(dest).isFile())
      throw new Error('Missing or circular re-export: ' + report.target);
  } else if (fs.existsSync(dest)) {
    if (!options.syntax || !report.target.startsWith(elabRoot + '/') || abs === dest ||
        fs.realpathSync(dest) !== dest || !moduleHeader(source).imports.some(i => i.module === report.module))
      throw new Error('Destination already exists: ' + report.target);
    previous = fs.readFileSync(dest, 'utf8');
    report.append = true;
  }
  const retire = whole || isImportOnly(updated);
  const destination = whole ? source : bridge ? null : previous !== null
    ? appendElab(previous, targetSource, report.target) : syntaxDestination(targetSource, report);
  // When the entire family moves, the old bridge must still expose imports
  // dropped from the destination to callers of the original module.
  const retained = new Set(importEntries(destination ?? '').map(e => e.line));
  const extra = !bridge && retire ? importEntries(source).filter(e => !retained.has(e.line)) : [];
  const expansion = updated + extra.map(e => e.line + '\n').join('');
  const callers = whole ? macroCallers(oldModule, report.module) : retire ? expandImportOnlyModule(oldModule, expansion) : [];
  if (!callers || callers.some(c => c.abs === dest || c.abs === abs))
    throw new Error('Cannot safely redirect all callers of ' + oldModule);
  if (!options.dryRun) {
    const changes = new Map();
    const expected = new Map([[abs, source]]);
    if (!bridge) {
      changes.set(dest, destination);
      expected.set(dest, previous);
    }
    for (const caller of callers) {
      changes.set(caller.abs, caller.updated);
      expected.set(caller.abs, caller.original);
    }
    // Include the source in the transaction so a failed build restores it.
    changes.set(abs, whole ? source : updated);
    applyExtraction(changes, () => {
      if (retire) fs.unlinkSync(abs);
      const result = spawnSync('lake', ['build', report.module, ...(retire ? callers.map(c => c.module) : [oldModule])], {
        cwd: REPO_ROOT, stdio: 'inherit',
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
      'whole-module': { type: 'boolean' },
    } });
    if (positionals.length !== 1) throw new Error('Expected one Syntax or Macro file');
    console.log(JSON.stringify(moveSyntax(positionals[0], { ...values, dryRun: values['dry-run'] }), null, 2));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
