import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

export const ROOT = fileURLToPath(new URL('../', import.meta.url));
const LEMMA_ROOT = path.join(ROOT, 'Lemma');

export function inputs(allowProbe = false) {
  const options = { 'output-dir': { type: 'string' } };
  if (allowProbe) options.probe = { type: 'boolean' };
  const { values, positionals } = parseArgs({ options, allowPositionals: true });
  const output = path.resolve(values['output-dir'] ?? path.join(ROOT, 'patch'));
  fs.mkdirSync(output, { recursive: true });
  return { output, probe: values.probe, files: collectInputs(positionals) };
}

function cls(n) {
  return n?.constructor?.name || "";
}

function walkLean(dir, out = []) {
  let ents;
  try {
    ents = fs.readdirSync(dir, { withFileTypes: true });
  } catch {
    return out;
  }
  for (const e of ents) {
    const fp = path.join(dir, e.name);
    if (e.isDirectory()) walkLean(fp, out);
    else if (e.isFile() && e.name.endsWith(".lean") && !e.name.endsWith(".echo.lean")) out.push(fp);
  }
  return out;
}

function lemmaNameOf(lemma) {
  const assign = (lemma.args || []).find((a) => cls(a) === "LeanAssign");
  const colon = assign?.args?.find((a) => cls(a) === "LeanColon");
  const argsNode = colon?.args?.find(
    (a) => cls(a) === "LeanArgsIndented" || cls(a) === "LeanArgsSpaceSeparated",
  );
  const nameToken = argsNode?.args?.find((a) => cls(a) === "LeanToken");
  return nameToken?.text || "";
}

function extractLemmas(ast) {
  return (ast.args || []).filter((a) => cls(a) === "LeanLemma" || cls(a) === "LeanTheorem");
}

function colonOfMain(ast) {
  const lemmas = extractLemmas(ast);
  const main = lemmas.find((l) => lemmaNameOf(l) === "main") || null;
  if (!main) return null;
  const assign = (main.args || []).find((a) => cls(a) === "LeanAssign");
  if (!assign) return null;
  return (assign.args || []).find((a) => cls(a) === "LeanColon") || null;
}

function folderOf(abs) {
  const rel = path.relative(LEMMA_ROOT, abs).replace(/\\/g, "/");
  return rel.split("/")[0];
}

function collectInputs(argv) {
  if (argv.length === 0) return walkLean(LEMMA_ROOT).sort();
  const files = [];
  for (const arg of argv) {
    const abs = path.resolve(arg);
    if (!fs.existsSync(abs)) {
      console.error("missing " + arg);
      continue;
    }
    if (fs.statSync(abs).isDirectory()) walkLean(abs, files);
    else if (abs.endsWith(".lean") && !abs.endsWith(".echo.lean")) files.push(abs);
  }
  return files.sort();
}

export { cls, lemmaNameOf, extractLemmas, colonOfMain, folderOf };
