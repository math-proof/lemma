#!/usr/bin/env node
/**
 * Create an indexed JSON regression fixture from a standalone Lean expression.
 *
 *   node scripts/json/regression/create_test_case.js \
 *     --lean '<lean expression>' --path <fixture.json>
 *
 * The output matches the indexed format consumed by `scripts/regression.js`
 * (see `Complex.AbsCeilSubDivMul3Arg.le.One.json`): `lean`, `regex[]`,
 * `suggestion[]`, `dag[]`, `json`, `fingerprint`. The file is overwritten.
 */
import fs from "node:fs";
import path from "node:path";
import { compile } from "../../../server/parser/lean.js";
import { strStmt } from "../../../server/parser/lean/utility.js";
import {
  json2regex, json2dag, json2pathPatterns, regex2dag,
} from "../../../server/parser/lean/json2regex.js";
import { infixFingerprint } from "../../../server/lean/infixFingerprint.js";

const USAGE =
  "usage: node scripts/json/regression/create_test_case.js --lean <leanExpression> --path <FilePath>";

function parseArgs(argv) {
  const options = {};
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "-h" || arg === "--help") {
      options.help = true;
    } else if (arg === "--lean" || arg === "--path") {
      const value = argv[++i];
      if (value == null || value === "") throw new Error(`${arg} requires a value`);
      options[arg.slice(2)] = value;
    } else {
      throw new Error(`unknown argument: ${arg}`);
    }
  }
  return options;
}

const norm = (s) => String(s || "")
  .split("\n")
  .filter((line) => !/^\s*--/.test(line))
  .join("\n")
  .replace(/\s+/g, "");
const loose = (s) => norm(s).replace(/[()]/g, "");

/** Same lookup as `scripts/regression.js`: the statement node printing as `lean`. */
function findNodeByText(root, text) {
  const target = loose(text);
  let hit = null;
  (function walk(node) {
    if (hit || !node || typeof node !== "object") return;
    if (Array.isArray(node)) {
      for (const item of node) walk(item);
      return;
    }
    let printed = "";
    try {
      printed = strStmt(node);
    } catch {
      printed = "";
    }
    if (printed && loose(printed) === target) {
      hit = node;
      return;
    }
    for (const child of node.args || []) walk(child);
  })(root);
  return hit;
}

function buildFixture(lean) {
  const tree = compile(`private lemma main : ${lean} := by\n  sorry\n`);
  const node = findNodeByText(tree, lean);
  if (!node) throw new Error(`no AST node prints as: ${lean}`);

  const toJson = () => node.toJSON({ leaves: new Map(), binders: [] });
  const json = toJson();
  const base = json2regex(json);
  const patterns = json2pathPatterns(json);
  const dag = patterns.map(({ regex }) => (regex === base ? json2dag(json) : regex2dag(regex)));

  return {
    lean,
    regex: patterns.map(({ regex }) => regex),
    suggestion: patterns.map(({ token }) => token),
    dag,
    json,
    fingerprint: infixFingerprint(toJson()),
  };
}

try {
  const options = parseArgs(process.argv.slice(2));
  if (options.help) {
    console.log(USAGE);
    process.exit(0);
  }
  if (!options.lean || !options.path) throw new Error(USAGE);

  const fixture = buildFixture(options.lean);
  const out = path.resolve(options.path);
  fs.mkdirSync(path.dirname(out), { recursive: true });
  fs.writeFileSync(out, JSON.stringify(fixture, null, 2) + "\n");
  console.log("wrote " + out);
  console.log("patterns: " + fixture.regex.length);
  console.log("fingerprint: " + fixture.fingerprint);
} catch (error) {
  console.error("error: " + error.message);
  process.exitCode = 1;
}
