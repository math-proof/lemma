#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { getMysqlPool } from '../server/lean/fetchLemmaMysql.js';
import { REPO_ROOT, isValidModuleName, moduleToLeanPath } from '../server/lean/modulePath.js';
import { parseFingerprintPattern } from './lean/fingerprintPattern.js';
import { searchFingerprintModules } from './search.js';

const USAGE = 'Usage: node scripts/repair.js --json <json-fingerprint>';

function printMatches(label, rows) {
  console.log(label + ' (' + rows.length + ' modules)');
  for (const row of rows) console.log(row.module + ' (' + row.matches + ' fingerprints)');
}

async function main() {
  const [flag, raw, ...extra] = process.argv.slice(2);
  if (flag === '--help') {
    console.log(USAGE);
    return;
  }
  if (flag !== '--json' || !raw || extra.length) {
    throw new Error(USAGE);
  }
  const pattern = parseFingerprintPattern(raw);
  const pool = getMysqlPool();
  if (!pool) throw new Error('MySQL is not configured');
  try {
    const before = await searchFingerprintModules(pool, pattern);
    printMatches('Modules to rebuild', before);
    const runner = fileURLToPath(new URL('./render.js', import.meta.url));
    let failures = 0;
    for (const { module } of before) {
      if (!isValidModuleName(module)) {
        console.error('Cannot rebuild invalid module ' + module);
        failures++;
        continue;
      }
      console.log('Rebuilding ' + module);
      const result = spawnSync(process.execPath, [runner, '--echo', moduleToLeanPath(module)], {
        cwd: REPO_ROOT, stdio: 'inherit',
      });
      if (result.status !== 0) {
        failures++;
        console.error('Rebuild failed for ' + module + ': ' + (result.error?.message ?? result.signal ?? result.status));
      }
    }
    const after = await searchFingerprintModules(pool, pattern);
    printMatches('Remaining matches', after);
    console.log('Failed rebuilds: ' + failures);
    if (failures || after.length) process.exitCode = 1;
  } finally {
    await pool.end();
  }
}

main().catch(error => {
  console.error(error.message);
  process.exitCode = 1;
});
