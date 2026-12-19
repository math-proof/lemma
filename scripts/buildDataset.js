#!/usr/bin/env node
/**
 * Build training.jsonl and testing.jsonl for the tree-position classifier.
 *
 * Each record is one main lemma under Lemma/. The label is the top-level
 * Lemma/<Section> folder. The current scripts/lemmaSection.js classifier
 * (via suggestExpressionPath) is run on that main lemma; if its section
 * does not match the folder, the instance is skipped.
 *
 * Usage: node scripts/buildDataset.js [--output-dir DIR] [PATH ...]
 * Split is stratified by label, 80% train / 20% test, deterministic.
 */
import fs from "fs";
import path from "path";
import crypto from "crypto";
import { suggestExpressionPath, compileLemmaSource } from './lemmaPath.js';
import { ROOT, inputs, cls, lemmaNameOf, extractLemmas, folderOf } from './leanDatasetInputs.js';

const { files, output } = inputs();
const OUT_TRAIN = path.join(output, "training.jsonl");
const OUT_TEST = path.join(output, "testing.jsonl");
const STATS = path.join(output, "tmp", "dataset_stats.json");

function signatureNode(lemma) {
  const assign = (lemma.args || []).find((a) => cls(a) === "LeanAssign");
  if (!assign) return null;
  const colon = (assign.args || []).find((a) => cls(a) === "LeanColon");
  if (colon) return colon;
  return assign;
}

function treeOf(node) {
  if (node == null || typeof node !== "object") return null;
  const children = [];
  for (const a of node.args || []) {
    const t = treeOf(a);
    if (t) children.push(t);
  }
  const out = { kind: cls(node) };
  if (typeof node.text === "string" && node.text.length) out.text = node.text;
  if (typeof node.superscript === "string" && node.superscript.length) out.superscript = node.superscript;
  if (typeof node.subscript === "string" && node.subscript.length) out.subscript = node.subscript;
  if (children.length) out.children = children;
  return out;
}

function splitBucket(rel) {
  const h = crypto.createHash("sha1").update(rel).digest();
  return h.readUInt32BE(0) % 100;
}


const kept = [];
const stats = {
  files: files.length,
  no_main: 0,
  parse_error: 0,
  classify_error: 0,
  mismatch: 0,
  kept: 0,
  train: 0,
  test: 0,
  by_label: {},
  mismatch_examples: [],
  error_examples: [],
};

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
    source = fs.readFileSync(abs, "utf8").replace(/\r\n/g, "\n");
  } catch (e) {
    stats.parse_error += 1;
    continue;
  }
  let ast;
  try {
    ast = compileLemmaSource(source);
  } catch (e) {
    stats.parse_error += 1;
    if (stats.error_examples.length < 20) stats.error_examples.push({ path: rel, stage: "parse", error: String(e.message || e) });
    continue;
  }
  const main = extractLemmas(ast).find((l) => lemmaNameOf(l) === "main");
  if (!main) {
    stats.no_main += 1;
    continue;
  }
  let predicted;
  try {
    predicted = suggestExpressionPath(abs, "main").section;
  } catch (e) {
    stats.classify_error += 1;
    if (stats.error_examples.length < 20) stats.error_examples.push({ path: rel, stage: "classify", error: String(e.message || e) });
    continue;
  }
  if (predicted !== folder) {
    stats.mismatch += 1;
    if (stats.mismatch_examples.length < 30) {
      stats.mismatch_examples.push({ path: rel, folder, predicted });
    }
    continue;
  }
  const sig = signatureNode(main);
  const tree = treeOf(sig || main);
  kept.push({
    path: rel,
    label: folder,
    section: predicted,
    tree,
  });
}

kept.sort((a, b) => (a.path < b.path ? -1 : a.path > b.path ? 1 : 0));

const byLabel = new Map();
for (const rec of kept) {
  if (!byLabel.has(rec.label)) byLabel.set(rec.label, []);
  byLabel.get(rec.label).push(rec);
}

const train = [];
const test = [];
for (const [label, rows] of [...byLabel.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
  const ordered = rows.slice().sort((a, b) => splitBucket(a.path) - splitBucket(b.path) || a.path.localeCompare(b.path));
  let nTest = Math.round(ordered.length * 0.2);
  if (ordered.length >= 2 && nTest === 0) nTest = 1;
  if (ordered.length >= 2 && nTest === ordered.length) nTest = ordered.length - 1;
  if (ordered.length === 1) nTest = 0;
  const testRows = ordered.slice(0, nTest);
  const trainRows = ordered.slice(nTest);
  test.push(...testRows);
  train.push(...trainRows);
  stats.by_label[label] = { kept: ordered.length, train: trainRows.length, test: testRows.length };
}

train.sort((a, b) => a.path.localeCompare(b.path));
test.sort((a, b) => a.path.localeCompare(b.path));

fs.writeFileSync(OUT_TRAIN, train.map((r) => JSON.stringify(r)).join("\n") + (train.length ? "\n" : ""));
fs.writeFileSync(OUT_TEST, test.map((r) => JSON.stringify(r)).join("\n") + (test.length ? "\n" : ""));

stats.kept = kept.length;
stats.train = train.length;
stats.test = test.length;
fs.mkdirSync(path.dirname(STATS), { recursive: true });
fs.writeFileSync(STATS, JSON.stringify(stats, null, 2));
console.log(JSON.stringify({ kept: stats.kept, train: stats.train, test: stats.test, no_main: stats.no_main, mismatch: stats.mismatch, parse_error: stats.parse_error, classify_error: stats.classify_error }));
