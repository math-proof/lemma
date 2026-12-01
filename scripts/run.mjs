#!/usr/bin/env node
import { runBulk } from './bulkRun.mjs';

const args = process.argv.slice(2);
if (args.length === 1 && ['--help', '-h'].includes(args[0])) {
  console.log('Usage: node scripts/run.mjs [-Modules pattern,pattern] [-limit size] [section ...] [--dry-run]');
} else {
  try {
    runBulk(args);
  } catch (error) {
    console.error('ERROR: ' + error.message);
    process.exitCode = 1;
  }
}
