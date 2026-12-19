#!/usr/bin/env node
// Usage: node scripts/dumpLeanAst.js [--colon] FILE
import fs from 'node:fs';
import { parseArgs } from 'node:util';
import { compile } from '../server/parser/lean.js';
import { cls, colonOfMain } from './leanDatasetInputs.js';

function dump(node, depth = 0) {
  const indent = '  '.repeat(depth);
  if (node == null || typeof node !== 'object') return indent + JSON.stringify(node ?? null);
  const bits = [cls(node)];
  if (typeof node.text === 'string') bits.push(JSON.stringify(node.text));
  for (const key of ['superscript', 'subscript', 'modifier']) {
    if (node[key] != null && node[key] !== '') bits.push(key + '=' + JSON.stringify(node[key]));
  }
  return [indent + bits.join(' '), ...(node.args ?? []).map(a => dump(a, depth + 1))].join('\n');
}

const { values, positionals } = parseArgs({
  options: { colon: { type: 'boolean' } },
  allowPositionals: true,
});
if (positionals.length !== 1) throw new Error('Expected one Lean source filename');
const ast = compile(fs.readFileSync(positionals[0], 'utf8'));
if (values.colon) {
  const colon = colonOfMain(ast);
  if (!colon) throw new Error('No main signature');
  console.log(JSON.stringify(colon.toJSON(), null, 2));
} else {
  console.log(dump(ast));
}
