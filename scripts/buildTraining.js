#!/usr/bin/env node
/**
 * Convert main lemmas under Lemma/ into patch/training.jsonl.
 *
 * Input tree: the LeanColon under LeanAssign of `lemma main`, after comments
 * are removed. The proof is not part of that node.
 *
 * The section comes from the current scripts/lemmaSection.js classifier,
 * through suggestExpressionPath. If that section differs from the top-level
 * Lemma/<folder>, the instance is skipped.
 *
 * Usage, from the repository root:
 *   node scripts/buildTraining.js [--probe] [--output-dir DIR] [PATH ...]
 *   node scripts/buildTraining.js Lemma/Vector/Eq_Ite_IteEqValS_10.lean
 */
import fs from "fs";
import path from "path";
import { suggestExpressionPath, compileLemmaSource } from './lemmaPath.js';
import { ROOT, inputs, cls, lemmaNameOf, extractLemmas, folderOf, colonOfMain } from './leanDatasetInputs.js';
import { compile } from '../server/parser/lean.js';

const { files, output, probe } = inputs(true);
const OUT = path.join(output, probe ? 'training_probe.jsonl' : 'training.jsonl');
const PARTIAL = path.join(output, 'tmp', 'training.partial.jsonl');

function stripComments(source) {
  return source
    .replace(/\/-[\s\S]*?-\//g, "")
    .split("\n")
    .map((line) => {
      const at = line.indexOf("--");
      return at >= 0 ? line.slice(0, at) : line;
    })
    .filter((line) => line.trim().length > 0)
    .join("\n");
}

function extractMainInput(source) {
  const text = source.replace(/\r\n/g, "\n");
  const startRe = /(?:^|\n)(?:private\s+|protected\s+)?(lemma|theorem)\s+main\b/;
  const m = startRe.exec(text);
  if (!m) return null;
  const keywordAt = m.index + m[0].indexOf(m[1]);
  const body = text.slice(keywordAt);
  const proofAt = body.search(/\n\s*--\s*proof\s*\n/);
  const head = proofAt >= 0 ? body.slice(0, proofAt) : body;
  const assign = head.lastIndexOf(":=");
  if (assign < 0) return null;
  const statement = head.slice(0, assign + 2);
  const cleaned = stripComments(statement).trim();
  if (!cleaned) return null;
  return cleaned + " sorry\n";
}

function isComment(node) {
  const c = cls(node);
  return c === "LeanLineComment" || c === "LeanBlockComment" || c === "LeanComment";
}

function dropComments(node) {
  if (node == null || typeof node !== "object") return node;
  if (!Array.isArray(node.args)) return node;
  node.args = node.args.filter((a) => !(a && typeof a === "object" && isComment(a)));
  for (const a of node.args) dropComments(a);
  return node;
}

function jsonTree(node) {
  if (node == null || typeof node !== "object") return null;
  dropComments(node);
  return node.toASTFeature();
}

const kept = [];
const stats = {
  files: files.length,
  no_main: 0,
  parse_error: 0,
  input_error: 0,
  classify_error: 0,
  mismatch: 0,
  kept: 0,
};

if (!probe) fs.mkdirSync(path.dirname(PARTIAL), { recursive: true });
const partial = probe ? null : fs.openSync(PARTIAL, 'w');

function writeSnapshot(records) {
  const text = records.map((r) => JSON.stringify(r)).join("\n") + (records.length ? "\n" : "");
  const tmpOut = OUT + ".tmp";
  fs.writeFileSync(tmpOut, text);
  fs.renameSync(tmpOut, OUT);
}

let i = 0;
for (const abs of files) {
  i += 1;
  if (i % 500 === 0) {
    console.error("progress " + i + "/" + files.length + " kept=" + kept.length + " mismatch=" + stats.mismatch);
  }
  const rel = path.relative(ROOT, abs).replace(/\\/g, "/");
  const folder = folderOf(abs);
  let source;
  try {
    source = fs.readFileSync(abs, "utf8");
  } catch {
    stats.parse_error += 1;
    continue;
  }
  let ast;
  try {
    ast = compileLemmaSource(source.replace(/\r\n/g, "\n"));
  } catch {
    stats.parse_error += 1;
    continue;
  }
  if (!extractLemmas(ast).some((l) => lemmaNameOf(l) === "main")) {
    stats.no_main += 1;
    continue;
  }
  const input = extractMainInput(source);
  if (!input) {
    stats.input_error += 1;
    continue;
  }
  let tree;
  try {
    tree = jsonTree(colonOfMain(compile(input)));
  } catch {
    stats.input_error += 1;
    continue;
  }
  if (!tree) {
    stats.input_error += 1;
    continue;
  }
  let predicted;
  try {
    predicted = suggestExpressionPath(abs, "main").section;
  } catch {
    stats.classify_error += 1;
    continue;
  }
  if (!predicted || predicted !== folder) {
    stats.mismatch += 1;
    continue;
  }
  const record = {
    path: rel,
    label: folder,
    section: predicted,
    tree,
  };
  kept.push(record);
  if (!probe) {
    fs.writeFileSync(partial, JSON.stringify(record) + '\n');
    if (kept.length % 100 === 0) writeSnapshot(kept);
  }
}

if (!probe) fs.closeSync(partial);

kept.sort((a, b) => a.path.localeCompare(b.path));
writeSnapshot(kept);
stats.kept = kept.length;
console.log(JSON.stringify(stats));
