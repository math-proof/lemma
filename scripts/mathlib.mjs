#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import readline from 'node:readline';
import { getMysqlPool } from '../server/lean/fetchLemmaMysql.mjs';
import { REPO_ROOT } from '../server/lean/modulePath.mjs';

async function scan(known) {
  const input = fs.createReadStream(path.join(REPO_ROOT, 'server', 'json', 'mathlib.jsonl'), { encoding: 'utf8' });
  const lines = readline.createInterface({ input, crlfDelay: Infinity });

  const seen = new Map();
  let total = 0;
  let missing = 0;
  try {
    for await (const line of lines) {
      const { name } = JSON.parse(line);
      total++;
      const key = name.toLowerCase();
      const previous = seen.get(key);
      if (previous) {
        console.log('duplicate: ' + name + ', old list : ' + JSON.stringify(previous));
        previous.push(name);
      } else {
        seen.set(key, [name]);
        if (!known.has(name.replace(/ +$/, ''))) {
          console.log(name);
          missing++;
        }
      }
    }
    console.log('finished, sum = ' + total);
    console.log('new entries = ' + missing);
  } finally {
    lines.close();
    input.destroy();
  }
}

async function main() {
  const db = getMysqlPool();
  if (!db) throw new Error('MySQL is not configured');
  try {
    const [rows] = await db.query('SELECT name FROM axiom.mathlib');
    await scan(new Set(rows.map(row => row.name.replace(/ +$/, ''))));
  } finally {
    await db.end();
  }
}

main().catch(error => {
  console.error(error.message);
  process.exitCode = 1;
});
