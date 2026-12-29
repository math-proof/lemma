#!/usr/bin/env node
/** node scripts/theoremMove.js [--theorem Namespace.name] [--dry-run] file.lean */
import { defPaths } from './defPath.js';
import { moveDef, renderMove } from './defMove.js';
import { theoremArgs } from './theoremPath.js';

try {
  const { file, name, dryRun } = theoremArgs(process.argv.slice(2), true);
  const { defs } = defPaths(file, { def: name, theoremOnly: true });
  if (defs.length !== 1) throw Error('Select one theorem with --theorem <name>');
  const report = moveDef(file, defs[0].name, { dryRun });
  console.log(renderMove(report));
  if (report.build && !report.build.ok) throw Error(report.build.output);
  if (!report.moved && !report.info.ok) process.exitCode = 1;
} catch (err) { console.error(err.message); process.exitCode = 1; }
