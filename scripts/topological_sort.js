#!/usr/bin/env node
/**
 * Order a todo list with prerequisites first. Run from the repository root.
 *
 *   node scripts/topological_sort.js tmp/agent/task.txt > tmp/agent/ordered.txt
 *   git ls-files 'Lemma/Nat/*.lean' | node scripts/topological_sort.js -
 *   echo '{"deploy":["test"],"test":["build"],"build":[]}' | node scripts/topological_sort.js --json -
 *
 * Text input starts each task with a repo-relative Lean path or dotted module.
 * Optional Markdown checkboxes and trailing notes stay with the task. Blank
 * lines and # comments stay in place. Local imports through unlisted files
 * constrain the order but only requested rows appear. External packages are
 * assumed available. JSON maps each task to its prerequisites, all listed.
 * Output goes to stdout only after validation. Use a different output file.
 */
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { lakeModuleTarget, moduleHeader, moduleStem } from './prune_import.js';

// Kahn's algorithm. Edges point from a prerequisite to its consumers.
// Include reachable intermediates in the counts, then project onto selected.
// Return null for cycles so callers can choose how to report them.
export function topologicalSort(selected, consumers) {
  const wanted = new Set(selected);
  const degree = new Map(Array.from(wanted, name => [name, 0]));
  for (const name of degree.keys()) {
    for (const next of consumers.get(name) ?? []) degree.set(next, (degree.get(next) ?? 0) + 1);
  }
  const ready = [...degree.keys()].filter(name => !degree.get(name));
  for (const name of ready) {
    for (const next of consumers.get(name) ?? []) {
      degree.set(next, degree.get(next) - 1);
      if (!degree.get(next)) ready.push(next);
    }
  }
  return ready.length === degree.size ? ready.filter(name => wanted.has(name)) : null;
}

function order(tasks, graph) {
  const result = topologicalSort(tasks, graph);
  if (!result) throw new Error('Dependency cycle detected. Cannot order the todo list.');
  return result;
}

function jsonTasks(text) {
  const deps = JSON.parse(text);
  if (!deps || typeof deps !== 'object' || Array.isArray(deps))
    throw new Error('Expected a JSON object mapping tasks to prerequisite arrays.');
  const tasks = Object.keys(deps);
  const graph = new Map(tasks.map(task => [task, new Set()]));
  for (const task of tasks) {
    if (!task.trim() || /[\r\n]/.test(task) || !Array.isArray(deps[task]))
      throw new Error('Expected a single-line task name and a prerequisite array.');
    for (const dep of deps[task]) {
      if (!graph.has(dep)) throw new Error(`Unknown prerequisite for ${task}: ${JSON.stringify(dep)}`);
      graph.get(dep).add(task);
    }
  }
  return order(tasks, graph).map(task => task + '\n').join('');
}

export function sortLeanTasks(text) {
  const lines = text.split(/\r?\n/);
  const rows = new Map();
  const slots = [];
  for (const [i, line] of lines.entries()) {
    if (/^\s*(?:#|$)/.test(line)) continue;
    const entry = line.trim().replace(/^[-*]\s+(?:\[[ xX]\]\s+)?/, '');
    const token = entry.match(/^(?:«[^»]+»|[^\s|«])+/u)?.[0];
    if (!token) throw new Error(`Missing Lean task on line ${i + 1}`);
    const name = token.endsWith('.lean') ? lakeModuleTarget(token.replace(/^\.\//, '')) : token;
    if (!rows.has(name)) rows.set(name, []);
    rows.get(name).push(line);
    slots.push(i);
  }
  const graph = new Map();
  const pending = new Set(rows.keys());
  for (const name of pending) {
    const file = moduleStem(name) + '.lean';
    const rel = path.relative('.', file);
    if (rel.startsWith('../') || path.isAbsolute(rel) || !fs.statSync(file, { throwIfNoEntry: false })?.isFile()) {
      if (rows.has(name)) throw new Error(`Missing local Lean file: ${file}`);
      continue;
    }
    for (const {module: dep} of moduleHeader(fs.readFileSync(file, 'utf8')).imports) {
      pending.add(dep);
      if (!graph.has(dep)) graph.set(dep, new Set());
      graph.get(dep).add(name);
    }
  }
  let pos = 0;
  for (const name of order(rows.keys(), graph)) {
    for (const line of rows.get(name)) lines[slots[pos++]] = line;
  }
  return lines.join(text.includes('\r\n') ? '\r\n' : '\n');
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const args = process.argv.slice(2);
  const usage = 'Usage: node scripts/topological_sort.js [--json] <task.txt | ->';
  try {
    if (args[0] === '--help') {
      console.log(usage);
      console.log('Lean paths/modules or --json {"task":["prerequisite"],"prerequisite":[]}. Writes prerequisites first to stdout.');
    } else {
      const json = args[0] === '--json';
      if (json) args.shift();
      if (args.length !== 1) throw new Error(usage);
      const text = fs.readFileSync(args[0] === '-' ? 0 : args[0], 'utf8');
      process.stdout.write(json ? jsonTasks(text) : sortLeanTasks(text));
    }
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
