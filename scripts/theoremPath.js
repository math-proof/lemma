#!/usr/bin/env node
/** Classify small data-oriented theorems. Use --theorem to select one. */
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { pathToFileURL } from 'node:url';
import { REPO_ROOT } from '../server/lean/modulePath.js';
import { compileForDefPath, defPaths, defSignature, unwrappedCommand } from './defPath.js';
import { moduleHeader } from './prune_import.js';
import { cls } from './lemmaSection.js';
import { blankLeanComments } from './lint/scan.js';

function simpleProof(node) {
  const assignment = node.args.find(a => cls(a) === 'LeanAssign');
  if (!assignment) return false;
  const body = assignment.rhs;
  const text = blankLeanComments(String(body)).trim();
  if (!text || /;|<;>|·|\||\b(?:sorry|admit|have|suffices|show|let|match|if|cases|rcases|obtain|induction|calc|constructor|split|case|next|first|repeat|all_goals|any_goals|focus|try|fun|do)\b/u.test(text)) return false;
  if (cls(body) !== 'LeanBy') return !/\bby\b/.test(text);
  if (/\bby\b/.test(text.replace(/^by\b/, ''))) return false;
  const steps = cls(body.arg) === 'LeanStatements' ? body.arg.args : [body.arg];
  return steps.filter(n => n && !n.is_comment?.() && cls(n) !== 'LeanCaret').length === 1;
}

// Check only the written parameter telescope. The conclusion itself may be
// an implication or a universal statement, which also elaborates to forallE.
function checkTypes(source, pending) {
  const header = moduleHeader(source);
  const at = header.insertAt || (header.legacy ? 0 : source.indexOf('module') + 6);
  const input = source.slice(0, at) + '\n' + (header.legacy ? '' : 'public meta ') +
    'import Lean\n' + source.slice(at);
  const names = pending.map(({name, count}) => '(' + JSON.stringify(name) + ', ' + count + ')').join(', ');
  const probe = `
open Lean Meta Elab Command in
run_cmd do
  let env ← getEnv
  for (label, count) in ([${names}] : List (String × Nat)) do
    let some info := env.find? label.toName | continue
    liftTermElabM do
      forallTelescope info.type fun xs _ => do
        let mut seen := 0
        let mut issues := #[]
        for x in xs do
          if seen == count then break
          let decl ← x.fvarId!.getDecl
          unless decl.binderInfo == .default do continue
          seen := seen + 1
          if ← isProp decl.type then
            issues := issues.push (toString decl.userName ++ " is a proof argument")
          else if (← whnf decl.type).isProp then
            issues := issues.push (toString decl.userName ++ " is a Prop parameter")
        if seen == count then
          IO.println ("THEOREM_CHECK " ++ (toJson (label, issues)).compress)
`;
  const result = spawnSync('./lake', ['env','lean','--stdin'], {
    cwd: REPO_ROOT, input: input + '\n' + probe, encoding: 'utf8', maxBuffer: 32 * 1024 * 1024,
  });
  if (result.status !== 0)
    throw Error('Cannot verify theorem parameters with Lean. ' + (result.error?.message ||
      (result.stdout + result.stderr).split('\n').filter(l => /error/i.test(l)).slice(0,3).join('\n') || result.stderr));
  return new Map(result.stdout.split('\n').filter(l => l.startsWith('THEOREM_CHECK ')).map(l => JSON.parse(l.slice(14))));
}

export function theoremPaths(file, name, options = {}) {
  const source = options.source ?? fs.readFileSync(file, 'utf8');
  const ast = options.ast ?? compileForDefPath(source);
  const nodes = new Map(ast.args.map(unwrappedCommand).filter(n => cls(n) === 'LeanTheorem').map(n => [n.line, n]));
  const {defs} = defPaths(file, {source, ast, def:name, theoremOnly:true});
  if (!defs.length || (name && defs.length !== 1)) throw Error('Select a unique theorem with --theorem <name>');
  const pending = [];
  const rows = defs.map(info => {
    const node = nodes.get(info.line);
    const count = defSignature(node).explicit.length;
    const errors = [];
    if (!info.classType || !count) errors.push('Use an explicit data receiver whose type matches a namespace component');
    if (!simpleProof(node)) errors.push('Use a direct proof term or one closing tactic');
    if (!errors.length) pending.push({name:info.name, count});
    return {...info, errors};
  });
  let checked = new Map(), failure;
  if (pending.length) {
    try { checked = checkTypes(source, pending); }
    catch (error) { failure = error.message; }
  }
  for (const row of rows) {
    if (!row.errors.length) row.errors.push(...(checked.get(row.name) ?? [failure || 'Cannot resolve explicit parameters']));
    if (row.errors.length) {
      row.errors.push('Use Lemma/ for results outside the theorem convention');
      row.expected = null;
      row.ok = false;
    }
  }
  return rows;
}

export function theoremArgs(args, move = false) {
  let file, name, dryRun = false, json = false;
  for (let i = 0; i < args.length; i++) {
    const arg = args[i];
    if (arg === '--theorem' && !name) name = args[++i];
    else if (move && arg === '--dry-run') dryRun = true;
    else if (!move && arg === '--json') json = true;
    else if (!file && !arg.startsWith('-')) file = arg;
    else throw Error('Unexpected argument ' + arg);
  }
  if (!file || (args.includes('--theorem') && !name)) throw Error('Expected [--theorem <name>] <file.lean>');
  return { file, name, dryRun, json };
}

if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  try {
    const {file,name,json} = theoremArgs(process.argv.slice(2));
    const rows = theoremPaths(file, name);
    if (json) console.log(JSON.stringify(rows,null,2));
    else for (const row of rows) {
      for (const warning of row.warnings ?? []) console.warn(warning);
      console.log(row.name + ' → ' + (row.expected ?? row.errors.join('. ')));
    }
    if (rows.some(row => !row.ok)) process.exitCode = 1;
  } catch (err) { console.error(err.message); process.exitCode = 1; }
}
