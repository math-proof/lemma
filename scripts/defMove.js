/**
 * Declaration relocation CLI:
 *
 *   node scripts/defMove.js [--def <name>] [--to <Module.Path>] [--dry-run|--no-build|--build-all|--force] <file.lean>
 *
 * Without --def, select only the first def in source order, skipping abbrevs and theorems.
 * --to overrides only the destination under Def, Abbrev or Theorem. The root is optional.
 *
 * This module owns source/target editing, import minimization, open-context
 * fingerprint verification, import-only source retirement, and final builds.
 * It imports the classifier helpers from `defPath.js` one-way.
 */
import fs from "fs";
import { applyMoveEdits } from "./moveVerification.js";
import path from "path";
import { pathToFileURL } from "url";
import { spawnSync } from "node:child_process";
import { importEntries, minimizeImports, moduleHeader, lakeModuleTarget } from "./prune_import.js";
export { lakeModuleTarget };
import { REPO_ROOT, fileExists } from "../server/lean/modulePath.js";
import { cls } from "./lemmaSection.js";
import { theoremPaths } from "./theoremPath.js";
import { publicSectionHeader, preambleCommand } from "./lint/scan.js";
import {
  compileForDefPath,
  defPaths,
  moduleDependsOn,
  namespaceName,
  unwrappedCommand,
  isDefLike,
} from "./defPath.js";

const LEAN_ENV = { ...process.env, LEAN_NUM_THREADS: "2" };

// ---------------------------------------------------------------------------
// Relocate a declaration to its canonical prescribed path.
// ---------------------------------------------------------------------------

/** The blank-line placeholder node the parser emits for an empty line. */
function isCaret(n) {
  return cls(n) === "LeanCaret";
}

/** Top-level statement children of the parsed module, in source order. */
function topChildren(ast) {
  return ast?.args || [];
}

function isVariableCommand(node) {
  if (cls(node) !== "LeanArgsSpaceSeparated") return false;
  const head = (node.args || []).find(child => !child.is_comment?.());
  return cls(head) === "LeanToken" && head.text === "variable";
}

/** Complete source text of a `variable` command, including indented continuation lines. */
function variableCommandText(node, lines) {
  const first = String(node).trim();
  if (!lines || !Number.isInteger(node.line)) return first;
  const start = node.line - 1;
  const indentation = (line) => (String(line ?? "").match(/^[ \t]*/) ?? [""])[0].length;
  const indent = indentation(lines[start]);
  let end = start + 1;
  while (end < lines.length) {
    if (lines[end].trim() === "") {
      let next = end + 1;
      while (next < lines.length && lines[next].trim() === "") next++;
      if (next >= lines.length || indentation(lines[next]) <= indent) break;
      end = next;
      continue;
    }
    if (indentation(lines[end]) <= indent) break;
    end++;
  }
  return lines.slice(start, end).map((line, index) => {
    const text = index === 0 ? line : line.slice(Math.min(indent, line.length));
    return (index === 0 ? text.trim() : text.trimEnd());
  }).join("\n").trimEnd();
}

export function moveContext(children, defIndex, source = null) {
  const lines = typeof source === "string"
    ? source.replace(/\r\n/g, "\n").split("\n")
    : Array.isArray(source) ? source : null;
  const scopes = [{ opens: [], variables: [], universes: [], scoped: false }];
  for (const node of children.slice(0, defIndex)) {
    switch (cls(node)) {
      case "LeanNamespace":
        scopes.push({ namespace: namespaceName(node), opens: [], variables: [], universes: [], scoped: true });
        break;
      case "LeanSection": {
        const publicSection = PUBLIC_SECTION.test(String(node).trim());
        // compileForDefPath masks meta, but preserves the original line numbers.
        const header = lines?.[node.line - 1] ?? String(node);
        const meta = /^(?:\s*@\[[^\]]*\])*\s*(?:public\s+)?meta\s+section\b/.test(header);
        scopes.push({ opens: [], variables: [], universes: [], meta, scoped: scopes.at(-1).scoped || !publicSection });
        break;
      }
      case "LeanEnd":
        if (scopes.length > 1) scopes.pop();
        break;
      case "LeanOpen":
        if (!node.local) scopes.at(-1).opens.push(String(node));
        break;
      default:
        if (cls(node) === "LeanArgsSpaceSeparated" && node.args?.[0]?.text === "universe")
          scopes.at(-1).universes.push(String(node).trim());
        if (isVariableCommand(node) && !node.local) {
          scopes.at(-1).variables.push(variableCommandText(node, lines));
        }
        break;
    }
  }
  const topOpens = scopes.filter(scope => !scope.scoped).flatMap(scope => scope.opens);
  const scopedOpens = scopes.filter(scope => scope.scoped).flatMap(scope => scope.opens);
  const topVariables = scopes.filter(scope => !scope.scoped).flatMap(scope => scope.variables);
  const scopedVariables = scopes.filter(scope => scope.scoped).flatMap(scope => scope.variables);
  return {
    meta: scopes.some(scope => scope.meta),
    opens: [...topOpens, ...scopedOpens],
    topOpens,
    scopedOpens,
    variables: [...topVariables, ...scopedVariables],
    variableScopes: scopes.map(scope => scope.variables.filter(v => !/\bin\s*$/.test(v)))
      .filter(group => group.length),
    topVariables,
    scopedVariables,
    universes: scopes.flatMap(scope => scope.universes),
    namespace: scopes.map(scope => scope.namespace).filter(Boolean).join("."),
  };
}

/** Balanced top-level `namespace … end` blocks: full dotted path and `end` line. */
function namespaceBlocks(ast) {
  const stack = [];
  const blocks = [];
  for (const node of topChildren(ast)) {
    const kind = cls(node);
    if (kind === "LeanNamespace") {
      const name = namespaceName(node);
      const parent = stack.at(-1)?.fullPath ?? "";
      stack.push({ name, fullPath: parent ? `${parent}.${name}` : name });
    } else if (kind === "LeanSection") {
      stack.push({ name: null, fullPath: stack.at(-1)?.fullPath ?? "" });
    } else if (kind === "LeanEnd") {
      const frame = stack.pop();
      if (frame?.name) blocks.push({ fullPath: frame.fullPath, endLine: node.line });
    }
  }
  return blocks;
}

/** `end` line of the last top-level namespace block whose full path matches. */
export function namespaceEndLine(source, namespace) {
  return namespaceBlocks(compileForDefPath(source))
    .filter(block => block.fullPath === namespace)
    .at(-1)?.endLine ?? null;
}

/** Insert `body` at the end of the namespace block that closes on `endLine`. */
export function insertIntoNamespaceBody(source, endLine, body) {
  const lines = source.split("\n");
  let at = endLine - 1;
  while (at > 0 && lines[at - 1].trim() === "") at -= 1;
  return [
    ...lines.slice(0, at),
    "",
    ...body.trimEnd().split("\n"),
    "",
    ...lines.slice(endLine - 1),
  ].join("\n");
}

/** Yield single-directive removals. Use AST command boundaries and leave
 * directives with unrecognized source formatting in place. */
function* withoutOneOpen(source) {
  const lines = source.split("\n");
  for (let node of topChildren(compileForDefPath(source))) {
    let offset = 0;
    while (cls(node) === "LeanOpen") {
      const line = node.line - 1;
      const text = lines[line];
      if (text === undefined) break;
      const directive = `${node.operator} ${node.arg}`;
      const escaped = directive.trim().split(/\s+/)
        .map(part => part.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"))
        .join("[ \\t]+");
      const tail = node.local
        ? "[ \\t]+in(?=[ \\t\\r]|$)[ \\t]*"
        : "[ \\t]*(?=--|\\r?$)";
      const prefix = new RegExp(`^[ \\t]*${escaped}${tail}`).exec(text.slice(offset));
      if (!prefix) break;
      const end = offset + prefix[0].length;
      const candidate = lines.slice();
      candidate[line] = text.slice(0, offset) + text.slice(end);
      if (!candidate[line].trim()) candidate.splice(line, 1);
      yield candidate.join("\n");
      const command = node.localCommand;
      if (!command) break;
      offset = command.line === node.line ? end : 0;
      node = command;
    }
  }
}

// Execute in the module under test, after its last declaration.
const openProbe = "run_cmd do Lean.Environment.defMoveFingerprints (← Lean.getEnv)\n";
const probeModule = "Def.Environment.IOUnit";
function ensureProbeImport(text) {
  const isModule = /^\s*module\b/m.test(text);
  const lines = text.split("\n");
  const wanted = isModule
    ? ["public meta import Lean.Elab.Command", "public meta import " + probeModule]
    : ["import Lean.Elab.Command", "import " + probeModule];
  const importAt = (moduleName) => lines.findIndex(line =>
    new RegExp(`^(?:public\\s+)?(?:meta\\s+)?import\\s+${moduleName}(?=\\s|$)`).test(line.trim()));
  const moduleAt = lines.findIndex(line => /^\s*module\b/.test(line));
  let insertAt = moduleAt >= 0 ? moduleAt + 1 : 0;
  for (const line of wanted) {
    const moduleName = line.split(/\s+/).pop().replace(/\./g, "\\.");
    const idx = importAt(moduleName);
    if (idx >= 0) {
      if (isModule && lines[idx].trim() !== line)
        lines[idx] = lines[idx].match(/^\s*/)[0] + line;
      insertAt = Math.max(insertAt, idx + 1);
      continue;
    }
    lines.splice(insertAt, 0, line);
    insertAt++;
  }
  return lines.join("\n");
}

export function withOpenProbe(text) {
  return ensureProbeImport(text) + "\n" + openProbe;
}

function fingerprintRows(rows) {
  return rows ? rows.split("\n").map(row => JSON.parse(row)) : [];
}

const LEAN_CAPTURE_MAX_BUFFER = 200 * 1024 * 1024;

function fingerprintDump(result, prefix) {
  const lines = (result.stdout ?? "").split("\n");
  if (result.error || result.status !== 0) {
    const diagnostic = lines.filter(line => !line.startsWith(prefix)).join("\n").trim();
    return { error: result.error?.message || diagnostic || result.stderr || "Lean probe failed" };
  }
  const rows = lines.filter(line => line.startsWith(prefix)).map(line =>
    normalizeFingerprintRow(line.slice(prefix.length)));
  return { rows: rows.sort().join("\n") };
}

function utf8Frame(text) {
  return Buffer.byteLength(text, "utf8") + ":" + text;
}

function parseFramedFields(payload) {
  const buf = Buffer.from(payload, "utf8");
  const fields = [];
  let i = 0;
  while (i < buf.length) {
    let colon = i;
    while (colon < buf.length && buf[colon] !== 0x3a) colon++;
    if (colon >= buf.length) return null;
    const len = Number(buf.slice(i, colon).toString("utf8"));
    if (!Number.isInteger(len) || len < 0) return null;
    const start = colon + 1;
    const end = start + len;
    if (end > buf.length) return null;
    fields.push(buf.slice(start, end).toString("utf8"));
    i = end;
  }
  return fields;
}

function decodeFramedNameKey(key) {
  if (!key.startsWith(".")) return null;
  const buf = Buffer.from(key, "utf8");
  const parts = [];
  let i = 0;
  while (i < buf.length) {
    if (buf[i] !== 0x2e) return null;
    i++;
    let colon = i;
    while (colon < buf.length && buf[colon] !== 0x3a) colon++;
    if (colon >= buf.length) return null;
    const len = Number(buf.slice(i, colon).toString("utf8"));
    if (!Number.isInteger(len) || len < 0) return null;
    const start = colon + 1;
    const end = start + len;
    if (end > buf.length) return null;
    parts.push(buf.slice(start, end).toString("utf8"));
    i = end;
  }
  return parts.join(".");
}

// Shared `_proof_N` / `_simp_N` auxiliaries keep their owner in the Lean probe
// fingerprint. Re-homing or renumbering that owner changes every sibling that
// still refers to the helper, even though the helper body is unchanged.
function canonicalGeneratedHelperKey(key) {
  const decoded = decodeFramedNameKey(key);
  if (!decoded) return key;
  if (/\._proof_\d+$/u.test(decoded) || /^_proof_\d+$/u.test(decoded))
    return "." + utf8Frame("_proof_N");
  if (/\._simp_\d+$/u.test(decoded) || /^_simp_\d+$/u.test(decoded))
    return "." + utf8Frame("_simp_N");
  return key;
}

// Recursive equation proofs retain the source span of each recursive call.
// Decode byte-framed fields so multiline metadata and literal strings stay distinct.
export function normalizeEquationPositions(text) {
  if (!text.includes("_recAppPos")) return text;
  const bytes = Buffer.from(text);
  const rows = [text.split("\n", 1)[0]];
  let i = bytes.indexOf(10) + 1;
  if (!i) return text;
  while (i < bytes.length) {
    const space = bytes.indexOf(32, i);
    if (space < 0) return text;
    const tag = bytes.toString("utf8", i, space);
    i = space + 1;
    const fields = [];
    while (i < bytes.length && bytes[i] !== 10) {
      const colon = bytes.indexOf(58, i);
      if (colon < 0) return text;
      const length = Number(bytes.toString("utf8", i, colon));
      if (!Number.isSafeInteger(length) || length < 0 || colon + 1 + length > bytes.length) return text;
      i = colon + 1;
      fields.push(bytes.toString("utf8", i, i + length));
      i += length;
    }
    if (tag === "data" && fields[0]?.startsWith("[(`_recApp,") && fields[0].includes("`_recAppPos,")) {
      fields[0] = fields[0].replace(/(byteIdx := |`_recAppPos, Lean\.DataValue\.ofNat )\d+/g,
        (_, prefix) => prefix + "0");
    }
    rows.push(tag + " " + fields.map(utf8Frame).join(""));
    i++;
  }
  return rows.join("\n");
}

function normalizeStructuralFingerprint(text) {
  return String(text ?? "").split("\n").map(line => {
    const space = line.indexOf(" ");
    if (space < 0) return line;
    const tag = line.slice(0, space);
    if (tag !== "c" && tag !== "proj") return line;
    const fields = parseFramedFields(line.slice(space + 1));
    if (!fields?.length) return line;
    fields[0] = canonicalGeneratedHelperKey(fields[0]);
    return tag + " " + fields.map(utf8Frame).join("");
  }).join("\n");
}

function normalizeFingerprintRow(row) {
  try {
    const parsed = JSON.parse(row);
    if (!Array.isArray(parsed) || parsed.length < 2) return row;
    if (/^«_private\.MODULE\..+\.eq_def»$/u.test(parsed[0]))
      parsed[1] = normalizeEquationPositions(parsed[1]);
    parsed[1] = normalizeStructuralFingerprint(parsed[1]);
    return JSON.stringify(parsed);
  } catch {
    return row;
  }
}

// Lean's pretty printer wraps `repr` at a fixed width, so replacing helper
// names or alpha-normalized binders post-print can leave whitespace-only
// differences. Collapse layout whitespace outside quoted names/strings.
function collapseLayoutWhitespace(text) {
  let out = "";
  let inString = false;
  let inQuotedName = false;
  let escaped = false;
  let pendingSpace = false;
  for (const ch of text) {
    if (inString) {
      out += ch;
      if (escaped) escaped = false;
      else if (ch === "\\") escaped = true;
      else if (ch === '"') inString = false;
      continue;
    }
    if (inQuotedName) {
      out += ch;
      if (ch === "»") inQuotedName = false;
      continue;
    }
    if (ch === '"' || ch === "«") {
      if (pendingSpace && out.length) out += " ";
      pendingSpace = false;
      if (ch === '"') inString = true;
      else inQuotedName = true;
      out += ch;
      continue;
    }
    if (/\s/u.test(ch)) {
      pendingSpace = true;
      continue;
    }
    if (pendingSpace && out.length) out += " ";
    pendingSpace = false;
    out += ch;
  }
  return out;
}

// The equation compiler shares `_sparseCasesOn_N` and generated match helpers
// (`<decl>.match_1`) between matches on the same shape. Moving or removing a
// declaration can re-home, rename, or renumber them without changing semantics.
// Owner and index are both module-local generation metadata.
export function normalizeFingerprintValue(text) {
  const normalized = String(text ?? "")
    // Elaborated Exprs use de Bruijn indices; binder display names in the
    // `forallE`/`lam`/`letE` repr are only alpha-renaming metadata.
    .replace(/(Lean\.Expr\.(?:forallE|lam|letE)\s+)`(?:«[^»]*»|[^\s()]+)/gu, "$1`_`")
    .replace(/`[^`\s()]*\._sparseCasesOn_\d+\b/gu, "`_sparseCasesOn_N")
    .replace(/`[^`\s()]*\.match_\d+(?:_\d+)*\b/gu, "`match_N")
    .replace(/`[^`\s()]*\._proof_\d+\b/gu, "`_proof_N")
    .replace(/`[^`\s()]*\._simp_\d+\b/gu, "`_simp_N");
  return collapseLayoutWhitespace(normalized);
}

// The Lean probe canonicalizes match helpers. `_proof_N` / `_simp_N` owners
// are rewritten in `normalizeStructuralFingerprint` before this comparison.
// Never rewrite string-literal fields: they may themselves resemble Lean repr.
function sameFingerprintValue(before, after) {
  return before === after;
}

function* privateReferences(value, name) {
  for (const line of (value ?? "").split("\n")) {
    if (!line.startsWith("c ")) continue;
    const key = parseFramedFields(line.slice(2))?.[0];
    const owner = key && decodeFramedNameKey(key);
    if (owner?.startsWith("_private.MODULE." + name + ".")) yield owner;
  }
}

// Unlike shared match helpers, these declarations must travel under their
// exact owner and name, with the original universe parameters, type and body.
export function verifiedMovedAuxiliaries(name, sourceBefore, sourceAfter, targetBefore, targetAfter) {
  const moved = new Set();
  // A lifted let-rec has a private name referenced by the moved body. Require
  // its equation and compiler implementation, not just a matching name prefix.
  const recursive = new Set();
  for (const owner of privateReferences(sourceBefore.get(name), name)) {
    if (["", ".eq_def", "._unsafe_rec"].every(suffix => sourceBefore.has("«" + owner + suffix + "»")))
      recursive.add(owner);
  }
  // A partial def's executable body lives in ._unsafe_rec. Follow only
  // reachable private implementation pairs, including mutually recursive ones.
  const implementations = new Set([name + "._unsafe_rec"]);
  const partial = new Set();
  for (const impl of implementations) {
    for (const ref of privateReferences(sourceBefore.get(impl), name)) {
      if (!ref.endsWith("._unsafe_rec")) continue;
      const decl = "«" + ref.slice(0, -"._unsafe_rec".length) + "»";
      const body = "«" + ref + "»";
      if (!sourceBefore.has(decl) || !sourceBefore.has(body)) continue;
      implementations.add(body);
      partial.add(decl);
      partial.add(body);
    }
  }
  for (const [decl, value] of sourceBefore) {
    if (sourceAfter.has(decl)) continue;
    const direct = decl.startsWith(name + ".") &&
      /^(?:_auto_\d+|_f|_sunfold|_unsafe_rec)$/.test(decl.slice(name.length + 1));
    const local = decl.startsWith("«") && decl.endsWith("»") ? decl.slice(1, -1) : "";
    const lifted = [...recursive].some(owner => local === owner || (local.startsWith(owner + ".") &&
      /^(?:eq_def|_unsafe_rec|_sparseCasesOn_\d+\.else_eq|match_\d+\._arg_pusher)$/.test(local.slice(owner.length + 1))));
    // Lean can generate equations for imported matchers on demand. Without a
    // local matcher to compare, insist on identical names AND fingerprints.
    const external = /^_private\.MODULE\..+\.match_\d+\.(?:eq_\d+|splitter)$/.test(local) &&
      !privateMatcherChild(decl, sourceBefore) && !privateMatcherChild(decl, targetAfter);
    if (!direct && !lifted && !external && !partial.has(decl)) continue;
    if (targetBefore.has(decl) || !targetAfter.has(decl) ||
        !sameFingerprintValue(value, targetAfter.get(decl)))
      throw Error(`Moving ${name} changes or drops elaborated auxiliary ${decl}`);
    moved.add(decl);
  }
  return moved;
}

function privateMatcherChild(name, rows) {
  const match = /^«(_private\.MODULE\..+\.match_\d+(?:_\d+)*)\.(eq_\d+|splitter)»$/u.exec(name);
  if (!match || !rows?.has("«" + match[1] + "»")) return null;
  return [rows.get("«" + match[1] + "»"), match[2]];
}

export function isGeneratedHelperName(name, rows) {
  if (privateMatcherChild(name, rows)) return true;
  const text = String(name ?? "").replace(/^«|»$/gu, "");
  // `<decl>._proof_N` and `<decl>._simp_N` are elaborator auxiliaries
  // (numeric-literal side proofs, well-founded obligations, simp lemmas, …)
  // and leave the module with their parent.
  return /\.(?:match_\d+(?:_\d+)*|_sparseCasesOn_\d+|_proof_\d+|_simp_\d+)$/u.test(text);
}

// Generated helpers are module-local implementation rows. Their keys can be
// re-homed or renumbered, so compare them by normalized value as a multiset.
function generatedHelperMultiset(rows) {
  const counts = new Map();
  for (const [decl, value] of rows) {
    if (!isGeneratedHelperName(decl, rows)) continue;
    // A matcher can change owner. Its equations must travel with an equivalent
    // matcher, retaining the equation number and full elaborated type and body.
    const child = privateMatcherChild(decl, rows);
    const key = child ? JSON.stringify([...child, value]) : value;
    const decls = counts.get(key);
    if (decls) decls.push(decl);
    else counts.set(key, [decl]);
  }
  return counts;
}

function mergeHelperMultisets(...multisets) {
  const merged = new Map();
  for (const multiset of multisets) {
    for (const [value, decls] of multiset) {
      const existing = merged.get(value);
      if (existing) existing.push(...decls);
      else merged.set(value, [...decls]);
    }
  }
  return merged;
}

// Helper declarations in `required` not covered by `available`, consumed as a
// multiset so two distinct helpers with the same normalized value need two
// matching rows.
function uncoveredHelpers(required, available) {
  const remaining = new Map([...available].map(([value, decls]) => [value, decls.length]));
  const missing = [];
  for (const [value, decls] of required) {
    let pool = remaining.get(value) ?? 0;
    for (const decl of decls) {
      if (pool > 0) pool--;
      else missing.push(decl);
    }
    remaining.set(value, pool);
  }
  return missing;
}

function pruneOpens(source, fingerprint, baseline) {
  for (;;) {
    let reduced = false;
    for (const candidate of withoutOneOpen(source)) {
      if (fingerprint(candidate) === baseline) {
        source = candidate;
        reduced = true;
        break;
      }
    }
    if (!reduced) return source;
  }
}


// Lean resolves each top-level module prefix from a single search root.
// Overlay the existing artifacts alongside the two modules rebuilt by the probe.
export function linkProbeArtifacts(build, artifacts, replaced) {
  if (!fs.existsSync(build)) return;
  fs.mkdirSync(artifacts, { recursive: true });
  for (const entry of fs.readdirSync(build, { withFileTypes: true })) {
    const input = path.join(build, entry.name);
    const output = path.join(artifacts, entry.name);
    const descendants = replaced.filter(file => file.startsWith(entry.name + path.sep));
    if (descendants.length) {
      linkProbeArtifacts(input, output, descendants.map(file => file.slice(entry.name.length + 1)));
    } else if (entry.isDirectory() ||
        !replaced.some(file => entry.name === file || entry.name.startsWith(file + "."))) {
      // A replaced file and a same-named directory of submodules coexist. Only
      // suppress stale file artifacts; the directory's submodules must stay visible.
      fs.symlinkSync(input, output, entry.isDirectory() ? "dir" : "file");
    }
  }
}

// Copy (not symlink) the on-disk artifacts of a module the probe will rewrite
// later: an earlier probe may import it, e.g. when the source file already
// publicly imports the target that is only written with `-o` after that probe.
function copyModuleArtifacts(build, artifacts, file) {
  const relative = file.replace(/\.lean$/, "");
  const from = path.join(build, relative);
  const stem = path.basename(from);
  let entries;
  try {
    entries = fs.readdirSync(path.dirname(from));
  } catch {
    return;
  }
  for (const entry of entries) {
    if (!entry.startsWith(stem + ".")) continue;
    const to = path.join(artifacts, relative + entry.slice(stem.length));
    fs.mkdirSync(path.dirname(to), { recursive: true });
    fs.copyFileSync(path.join(path.dirname(from), entry), to);
  }
}

function verifyMove(original, source, target, sourceRel, targetRel, name, existingTarget, targetModule, consolidate = false) {
  if (path.isAbsolute(sourceRel) || sourceRel.split(path.sep).includes("..")) {
    throw new Error("Open-context verification requires a source file inside the repository");
  }
  const dir = fs.mkdtempSync(path.join(REPO_ROOT, "tmp", "def-path-open-"));
  const artifacts = path.join(dir, "artifacts");
  const artifact = file => path.join(artifacts, file.replace(/\.lean$/, ".olean"));
  const fingerprints = new Map();
  const run = (file, text, args = []) => {
    const probe = path.join(dir, file);
    fs.mkdirSync(path.dirname(probe), { recursive: true });
    fs.writeFileSync(probe, text, "utf8");
    return spawnSync("lake", [
      "env", "bash", "-c", 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j 2 "$@"',
      "defPath", artifacts, `--root=${dir}`, ...args, probe,
    ], { cwd: REPO_ROOT, env: LEAN_ENV, encoding: "utf8", maxBuffer: LEAN_CAPTURE_MAX_BUFFER });
  };
  const rowPrefix = "DEF_PATH_OPEN ";
  const probe = (file, text) => {
    const key = file + "\0" + text;
    if (fingerprints.has(key)) return fingerprints.get(key);
    const fingerprint = fingerprintDump(run(file, withOpenProbe(text)), rowPrefix);
    fingerprints.set(key, fingerprint);
    return fingerprint;
  };
  const requireRows = (file, text) => {
    const result = probe(file, text);
    if (result.rows == null) throw new Error(`Could not verify the move in ${file}: ${result.error}`);
    return result.rows;
  };
  try {
    const outputFiles = [sourceRel, targetRel].map(file => file.replace(/\.lean$/, ""));
    const build = path.join(REPO_ROOT, ".lake", "build", "lib", "lean");
    for (const root of new Set(outputFiles.map(file => file.split(path.sep)[0]))) {
      const nested = outputFiles.filter(file => file.startsWith(root + path.sep));
      if (nested.length) linkProbeArtifacts(path.join(build, root), path.join(artifacts, root),
        nested.map(file => file.slice(root.length + 1)));
    }
    for (const file of [sourceRel, targetRel]) fs.mkdirSync(path.dirname(artifact(file)), { recursive: true });
    if (existingTarget != null) copyModuleArtifacts(build, artifacts, targetRel);
    const sourceModule = sourceRel.replace(/\.lean$/, "").split(path.sep).join(".");
    if (dependsOnModule(target, sourceModule)) {
      throw new Error(`The target imports its source module ${sourceModule}`);
    }
    if (dependsOnModule(target, targetModule)) {
      throw new Error(`The target imports itself: ${targetModule}`);
    }
    const before = requireRows(sourceRel, original);
    if (consolidate) {
      // The original destination depends on the pre-move source. Never use
      // a stale repository olean to establish its reference fingerprint.
      const baseline = run(sourceRel, original, ["-o", artifact(sourceRel)]);
      if (baseline.status !== 0) throw Error("Cannot build original source: " + compileFailure(baseline));
      const visible = run("OriginalCaller.lean", `module\npublic import ${sourceModule}\n#check _root_.${name}\n`);
      if (visible.status !== 0) throw Error("Consolidation requires a public declaration: " + name);
    }
    const targetRows = requireRows(targetRel, target);
    const sourceBefore = new Map(fingerprintRows(before));
    const targetAfter = new Map(fingerprintRows(targetRows));
    // Name.toString drops keyword escapes. Keep the source spelling for
    // #check, and never flatten a quoted component containing a dot.
    const key = name.replace(/«([^»]*)»/gu, (quoted, part) =>
      /^[\p{L}_][\p{L}\p{N}_'!?]*$/u.test(part) ? part : quoted);
    const moved = targetAfter.get(key);
    if (!sourceBefore.has(key) || moved === undefined || !sameFingerprintValue(sourceBefore.get(key), moved)) {
      throw new Error(`Moving ${name} changes its elaborated type or value`);
    }
    const targetBefore = new Map(fingerprintRows(
      existingTarget == null ? "" : requireRows(targetRel, existingTarget),
    ));
    if (existingTarget != null) {
      const changedTargetDecls = [...targetBefore]
        .filter(([decl, value]) => !isGeneratedHelperName(decl, targetBefore) &&
          (!targetAfter.has(decl) || !sameFingerprintValue(value, targetAfter.get(decl))))
        .map(([decl]) => decl);
      const changedTargetHelpers = uncoveredHelpers(
        generatedHelperMultiset(targetBefore), generatedHelperMultiset(targetAfter));
      if (changedTargetDecls.length || changedTargetHelpers.length) {
        throw new Error("Moving the declaration changes existing target declarations: " +
          [...changedTargetDecls, ...changedTargetHelpers].join(", "));
      }
      const bridge = importEntries(source).find(entry => entry.module === targetModule);
      // Judge exposure against the source as it exists on disk before the edit,
      // not an in-memory variant that may have had the target import stripped.
      const preEdit = fs.readFileSync(path.join(REPO_ROOT, sourceRel), "utf8");
      const legacy = !/^\s*module\s*$/m.test(preEdit);
      const alreadyReexported = importEntries(preEdit).some(entry =>
        entry.module === targetModule && (legacy || entry.prefix === "public import"));
      if (!consolidate && targetBefore.size && (legacy || bridge?.prefix === "public import") && !alreadyReexported) {
        throw new Error("The compatibility import could expose existing target declarations to source callers");
      }
    }
    target = pruneOpens(target, text => probe(targetRel, text).rows, targetRows);
    const oldTargetImports = new Set(importEntries(existingTarget ?? "")
      .filter(entry => entry.prefix.includes("public")).map(entry => entry.module));
    if (consolidate) for (const entry of importEntries(original)) oldTargetImports.add(entry.module);
    const dependsOnSource = text => dependsOnModule(text, sourceModule);
    const dependsOnTarget = text => dependsOnModule(text, targetModule);
    if (dependsOnSource(target)) throw new Error(`The target imports its source module ${sourceModule}`);
    if (dependsOnTarget(target)) throw new Error(`The target imports itself: ${targetModule}`);
    const beforePruning = target;
    const pruneTarget = standalone => minimizeImports(beforePruning, text =>
      !dependsOnSource(text) && !dependsOnTarget(text) &&
      probe(targetRel, text).rows === targetRows && (!standalone || run(targetRel, text).status === 0), {
      tryGroups: true,
      dependencies: entry => entry.prefix.includes("meta") ? [] :
        repoLocalImports(entry.module, { publicOnly: entry.prefix === "public import" }),
      keep: entry => entry.prefix.includes("public") && oldTargetImports.has(entry.module),
    });
    target = pruneTarget(false);
    if (dependsOnSource(target)) throw new Error(`The target imports its source module ${sourceModule}`);
    if (dependsOnTarget(target)) throw new Error(`The target imports itself: ${targetModule}`);
    const buildTarget = () => run(targetRel, target, ["-o", artifact(targetRel)]);
    let built = buildTarget();
    // Probe-only imports can accidentally supply Lean parser or elaborator names.
    // Pay for standalone checks only when the actual pruned module failed.
    if (built.status !== 0 && target !== beforePruning && !built.signal && !built.error) {
      target = pruneTarget(true);
      built = buildTarget();
    }
    if (built.status !== 0) throw new Error(`Could not build temporary target: ${built.error?.message || built.stdout || built.stderr}`);
    const sourceRows = requireRows(sourceRel, source);
    const sourceAfter = new Map(fingerprintRows(sourceRows));
    const movedAux = verifiedMovedAuxiliaries(key, sourceBefore, sourceAfter, targetBefore, targetAfter);
    const sourceHelpersBefore = generatedHelperMultiset(sourceBefore);
    const sourceHelpersAfter = generatedHelperMultiset(sourceAfter);
    const targetHelpersBefore = generatedHelperMultiset(targetBefore);
    const targetHelpersAfter = generatedHelperMultiset(targetAfter);
    // Non-helper declarations are keyed and checked strictly. Removing a
    // declaration can re-home or renumber generated match helpers, and it
    // drops that declaration's `_proof_N` / `_simp_N` auxiliaries, so helper
    // rows are compared by normalized value multisets instead of by key.
    const changedSourceDecls = [...sourceAfter]
      .filter(([decl, value]) => !isGeneratedHelperName(decl, sourceAfter) && sourceBefore.has(decl) &&
        !sameFingerprintValue(sourceBefore.get(decl), value))
      .map(([decl]) => decl);
    const droppedSourceDecls = [...sourceBefore]
      .filter(([decl]) => !isGeneratedHelperName(decl, sourceBefore) && decl !== key && !movedAux.has(decl) && !sourceAfter.has(decl))
      .map(([decl]) => decl);
    const changedSourceHelpers = uncoveredHelpers(sourceHelpersAfter, sourceHelpersBefore);
    if (changedSourceDecls.length || droppedSourceDecls.length || changedSourceHelpers.length) {
      throw new Error("Moving the declaration changes elaborated declarations in the source file: " +
        [...changedSourceDecls, ...droppedSourceDecls, ...changedSourceHelpers].join(", "));
    }
    const introducedSourceDecls = [...sourceAfter]
      .filter(([decl]) => !isGeneratedHelperName(decl, sourceAfter) && !sourceBefore.has(decl))
      .map(([decl]) => decl);
    if (introducedSourceDecls.length) {
      throw new Error("Moving the declaration introduces elaborated declarations in the source file: " +
        introducedSourceDecls.join(", "));
    }
    const knownHelpers = mergeHelperMultisets(sourceHelpersBefore, targetHelpersBefore);
    const droppedSourceHelpers = uncoveredHelpers(sourceHelpersBefore,
      mergeHelperMultisets(sourceHelpersAfter, targetHelpersAfter));
    if (droppedSourceHelpers.length) {
      throw new Error(`Moving ${name} changes or drops elaborated declaration ${droppedSourceHelpers.join(", ")}`);
    }
    const introducedTargetHelpers = uncoveredHelpers(targetHelpersAfter, knownHelpers);
    const introducedTargetDecls = [...targetAfter]
      .filter(([decl]) => !isGeneratedHelperName(decl, targetAfter) && !targetBefore.has(decl) && decl !== key && !movedAux.has(decl))
      .map(([decl]) => decl);
    if (introducedTargetDecls.length || introducedTargetHelpers.length) {
      throw new Error(`Moving ${name} introduces elaborated declarations: ` +
        [...introducedTargetDecls, ...introducedTargetHelpers].join(", "));
    }
    source = pruneOpens(source, text => probe(sourceRel, text).rows, sourceRows);
    const targetPublic = new Set(importEntries(target)
      .filter(entry => entry.prefix === "public import").map(entry => entry.module));
    const publicBridge = importEntries(source).some(entry =>
      entry.module === targetModule && entry.prefix === "public import");
    const legacySource = !/^\s*module\s*$/m.test(original);
    if (legacySource && !/^\s*module\s*$/m.test(target)) {
      for (const entry of importEntries(target)) targetPublic.add(entry.module);
    }
    source = minimizeImports(source, text => probe(sourceRel, text).rows === sourceRows, {
      tryGroups: true,
      keep: entry => (entry.prefix.includes("public") || (legacySource && !entry.prefix.includes("meta"))) &&
        (entry.module === targetModule || (!legacySource && !publicBridge) ||
          entry.prefix.includes("meta") || !targetPublic.has(entry.module)),
    });
    if (legacySource || publicBridge) {
      const builtSource = run(sourceRel, source, ["-o", artifact(sourceRel)]);
      if (builtSource.status !== 0) {
        throw new Error(`Could not build temporary source: ${builtSource.error?.message || builtSource.stdout || builtSource.stderr}`);
      }
      const header = legacySource ? "import" : "module\npublic import";
      const caller = run("DefPathCaller.lean",
        `${header} ${sourceModule}\n\n#check _root_.${name}\n`);
      if (caller.status !== 0) {
        throw new Error(`Source callers cannot reach ${name}: ${caller.error?.message || caller.stdout || caller.stderr}`);
      }
    }
    return { source, target };
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

function assertRepoRelative(sourceRel) {
  if (path.isAbsolute(sourceRel) || sourceRel.split(path.sep).includes("..")) {
    throw new Error("Open-context verification requires a source file inside the repository");
  }
}

function compileFailure(result) {
  return result.error?.message || result.stdout || result.stderr;
}

// Same probe root as `verifyMove`: repo oleans on LEAN_PATH, source and target
// rebuilt in the temp root. Acceptance is process status only — no fingerprint.
function openCompileSession(sourceRel, targetRel, existingTarget) {
  assertRepoRelative(sourceRel);
  const dir = fs.mkdtempSync(path.join(REPO_ROOT, "tmp", "def-path-open-"));
  const artifacts = path.join(dir, "artifacts");
  const artifact = file => path.join(artifacts, file.replace(/\.lean$/, ".olean"));
  const run = (file, text, args = []) => {
    const probe = path.join(dir, file);
    fs.mkdirSync(path.dirname(probe), { recursive: true });
    fs.writeFileSync(probe, text, "utf8");
    return spawnSync("lake", [
      "env", "bash", "-c", 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j 2 "$@"',
      "defPath", artifacts, `--root=${dir}`, ...args, probe,
    ], { cwd: REPO_ROOT, env: LEAN_ENV, encoding: "utf8", maxBuffer: LEAN_CAPTURE_MAX_BUFFER });
  };
  const outputFiles = [sourceRel, targetRel].map(file => file.replace(/\.lean$/, ""));
  const build = path.join(REPO_ROOT, ".lake", "build", "lib", "lean");
  for (const root of new Set(outputFiles.map(file => file.split(path.sep)[0]))) {
    const nested = outputFiles.filter(file => file.startsWith(root + path.sep));
    if (nested.length) linkProbeArtifacts(path.join(build, root), path.join(artifacts, root),
      nested.map(file => file.slice(root.length + 1)));
  }
  for (const file of [sourceRel, targetRel]) fs.mkdirSync(path.dirname(artifact(file)), { recursive: true });
  if (existingTarget != null) copyModuleArtifacts(build, artifacts, targetRel);
  return { run, artifact, close: () => fs.rmSync(dir, { recursive: true, force: true }) };
}

export { moduleDependsOn };

function dependsOnModule(text, targetModule) {
  return importEntries(text).some(entry => moduleDependsOn(entry.module, targetModule));
}

/**
 * Compile-only import minimization. `--force` uses this instead of the
 * fingerprint comparison inside `verifyMove`. `instanceMove` minimizes the
 * file it creates with `minimizeSource: false`.
 *
 * A candidate is accepted only when `run` exits 0. Public imports that were
 * already on an existing target stay (`keep`). `meta` imports are not expanded.
 * The target is rejected when it reaches the source module or itself.
 */
export function minimizeCompiled(source, target, sourceRel, targetRel, {
  existingTarget = null,
  targetModule,
  original = source,
  name = null,
  minimizeSource = true,
} = {}) {
  const sourceModule = sourceRel.replace(/\.lean$/, "").split(path.sep).join(".");
  const session = openCompileSession(sourceRel, targetRel, existingTarget);
  const compiles = (file, text) => session.run(file, text).status === 0;
  const acceptOpen = file => text => (compiles(file, text) ? "ok" : null);
  try {
    const dependsOnSource = text => dependsOnModule(text, sourceModule);
    const dependsOnTarget = text => dependsOnModule(text, targetModule);
    if (dependsOnSource(target)) {
      throw new Error(`The target imports its source module ${sourceModule}`);
    }
    if (dependsOnTarget(target)) {
      throw new Error(`The target imports itself: ${targetModule}`);
    }
    const initial = session.run(targetRel, target);
    if (initial.status !== 0) {
      throw new Error(`Could not build temporary target: ${compileFailure(initial)}`);
    }
    target = pruneOpens(target, acceptOpen(targetRel), "ok");
    const oldTargetImports = new Set(importEntries(existingTarget ?? "")
      .filter(entry => entry.prefix.includes("public")).map(entry => entry.module));
    if (dependsOnSource(target)) throw new Error(`The target imports its source module ${sourceModule}`);
    if (dependsOnTarget(target)) throw new Error(`The target imports itself: ${targetModule}`);
    target = minimizeImports(target, text => !dependsOnSource(text) && !dependsOnTarget(text) &&
      compiles(targetRel, text), {
      dependencies: entry => entry.prefix.includes("meta") ? [] :
        repoLocalImports(entry.module, { publicOnly: entry.prefix === "public import" }),
      keep: entry => entry.prefix.includes("public") && oldTargetImports.has(entry.module),
    });
    if (dependsOnSource(target)) throw new Error(`The target imports its source module ${sourceModule}`);
    if (dependsOnTarget(target)) throw new Error(`The target imports itself: ${targetModule}`);
    const built = session.run(targetRel, target, ["-o", session.artifact(targetRel)]);
    if (built.status !== 0) {
      throw new Error(`Could not build temporary target: ${compileFailure(built)}`);
    }
    if (!minimizeSource) return { source, target };
    const sourceBuilt = session.run(sourceRel, source);
    if (sourceBuilt.status !== 0) {
      throw new Error(`Could not build temporary source: ${compileFailure(sourceBuilt)}`);
    }
    source = pruneOpens(source, acceptOpen(sourceRel), "ok");
    const targetPublic = new Set(importEntries(target)
      .filter(entry => entry.prefix === "public import").map(entry => entry.module));
    const publicBridge = importEntries(source).some(entry =>
      entry.module === targetModule && entry.prefix === "public import");
    const legacySource = !/^\s*module\s*$/m.test(original);
    if (legacySource && !/^\s*module\s*$/m.test(target)) {
      for (const entry of importEntries(target)) targetPublic.add(entry.module);
    }
    source = minimizeImports(source, text => compiles(sourceRel, text), {
      keep: entry => (entry.prefix.includes("public") || (legacySource && !entry.prefix.includes("meta"))) &&
        (entry.module === targetModule || (!legacySource && !publicBridge) ||
          entry.prefix.includes("meta") || !targetPublic.has(entry.module)),
    });
    if (name && (legacySource || publicBridge)) {
      const builtSource = session.run(sourceRel, source, ["-o", session.artifact(sourceRel)]);
      if (builtSource.status !== 0) {
        throw new Error(`Could not build temporary source: ${compileFailure(builtSource)}`);
      }
      const header = legacySource ? "import" : "module\npublic import";
      const caller = session.run("DefPathCaller.lean",
        `${header} ${sourceModule}\n\n#check _root_.${name}\n`);
      if (caller.status !== 0) {
        throw new Error(`Source callers cannot reach ${name}: ${compileFailure(caller)}`);
      }
    }
    return { source, target };
  } finally {
    session.close();
  }
}

/** 1-indexed line of the docstring sitting directly above a top-level def.
 *  Blank lines left by stripped `@[...]` attributes are skipped. Null when none. */
export function precedingDocLine(children, defIndex) {
  let j = defIndex - 1;
  while (j >= 0 && isCaret(children[j])) j--;
  if (j >= 0 && cls(children[j]) === "LeanDocString") return children[j].line;
  return null;
}

function isCommentNode(node) {
  if (cls(node) === "LeanDocString") return false;
  return !!(node?.is_comment?.() || cls(node) === "LeanLineComment" || cls(node) === "LeanBlockComment");
}

/** `set_option … in` scopes the option to the following command. The parser
 *  emits that command as a sibling, so the wrapper is not nested on the def. */
export function isLocalSetOption(node, lines = null) {
  if (cls(node) !== "LeanSetOption") return false;
  const line = lines?.[node.line - 1] ?? String(node);
  return /\bset_option\b/.test(line) && /\bin\b/.test(String(node) + "\n" + line);
}

/** 1-indexed start line of the docstring and/or `set_option … in` wrappers
 *  that belong to the declaration at `defIndex`. Comments between those
 *  wrappers and the declaration stay inside the extracted line range. */
export function precedingDeclLeadLine(children, defIndex, lines = null) {
  let j = defIndex - 1;
  let lead = null;
  while (j >= 0) {
    const node = children[j];
    if (isCaret(node) || isCommentNode(node)) {
      j--;
      continue;
    }
    if (cls(node) === "LeanDocString" || isLocalSetOption(node, lines)) {
      lead = node.line;
      j--;
      continue;
    }
    break;
  }
  return lead;
}

/** Leading spaces/tabs on a source line. */
function lineIndent(line) {
  return (String(line ?? "").match(/^[ \t]*/) ?? [""])[0].length;
}

/** True when `sourceLine` continues the declaration that starts at `declIndent`.
 *  Equation arms (`| …`) and their indented bodies can be split off as separate
 *  parser nodes; they belong to the preceding declaration. */
function isDeclarationContinuation(sourceLine, declIndent) {
  if (/^\s*\|/.test(sourceLine)) return true;
  return sourceLine.trim() !== "" && lineIndent(sourceLine) > declIndent;
}

/** 1-indexed line of the next non-blank top-level sibling, or null at EOF.
 *  Detached equation arms and their bodies can appear as separate parser nodes
 *  (for example around tactic quotations or `do` blocks); they belong to the
 *  preceding declaration. */
export function nextSiblingLine(children, defIndex, lines) {
  const declLine = children[defIndex]?.line;
  const declIndent = lineIndent(lines?.[declLine - 1] ?? "");
  for (let i = defIndex + 1; i < children.length; i++) {
    const node = children[i];
    if (isCaret(node)) continue;
    const sourceLine = lines?.[node.line - 1] ?? "";
    if (lines && isDeclarationContinuation(sourceLine, declIndent)) continue;
    return node.line;
  }
  return null;
}

/** Source block of a top-level def (docstring + attributes + declaration) and the
 *  0-indexed [start, end) line range to delete from the source file.
 *
 *  Both boundaries come straight from the raw AST: `defLine` is the moved
 *  declaration's own `node.line` and `nextLine` is the next top-level sibling's
 *  `node.line`. For `def`/`lemma`/`theorem` the parser anchors `node.line` at the
 *  first leading `@[` attribute (or at the keyword when there is none), so the
 *  moved declaration's attribute block is already included at the start and the
 *  next sibling's is already excluded at the end — no text search is required.
 *  (Verified repo-wide over Def/Theorem/Lemma: zero declarations whose `.line`
 *  lags behind a leading attribute.)
 */
export function extractDefBlock(source, defLine, docLine, nextLine) {
  const lines = source.split("\n");
  const startIdx = (docLine ?? defLine) - 1;
  let endIdx = nextLine != null ? nextLine - 1 : lines.length;
  // Leave the blank separator before the next sibling in the source. collapseBlankRun
  // normalizes it after deletion; keeping it out of the moved block avoids gluing
  // the next sibling directly to the preceding section/header.
  const floor = defLine;
  while (endIdx > floor && lines[endIdx - 1].trim() === "") endIdx--;
  return { startIdx, endIdx, block: lines.slice(startIdx, endIdx).join("\n") };
}

/** Collapse a run of 2+ blank lines at a 0-indexed seam down to a single one. */
export function collapseBlankRun(lines, seam) {
  let i = seam;
  while (i > 0 && lines[i - 1] === "") i--;
  let j = seam;
  while (j < lines.length && lines[j] === "") j++;
  if (j - i > 1) lines.splice(i, j - i - 1);
  return lines;
}

const PUBLIC_SECTION = /^(?:@\[[^\]\n]*\]\s+)*public\s+(?:(?:noncomputable|meta)\s+)?section\b/;

function inheritMeta(block, offset) {
  const lines = block.split("\n");
  const header = /^(\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public)\s+)?)(meta\s+)?((?:(?:noncomputable|unsafe|partial|nonrec)\s+)*(?:def|abbrev|theorem|lemma))\b/;
  const match = header.exec(lines[offset]);
  // Preserve unusual layouts verbatim and limit the section to this one command.
  if (!match) return null;
  if (!match[2]) lines[offset] = lines[offset].replace(header, "$1meta $3");
  return lines.join("\n");
}

/** `header-spacing` as the linter enforces it: in a `module` file the `module`
 *  line, its imports, `open` / `set_option` and `@[expose] public section` form
 *  one contiguous preamble, then exactly two blank lines before the body.
 *  Generated targets and rewritten sources run through this so a move never
 *  leaves a file that needs a manual lint fix. Non-module sources are unchanged. */
export function normalizeModuleHeader(source) {
  const lines = source.split("\n");
  if (!/^module\b/.test(lines[0] ?? "")) return source;
  const preamble = [lines[0]];
  let openContinuation = false;
  let i = 1;
  for (; i < lines.length; i++) {
    const line = lines[i];
    if (/^\s*$/.test(line)) continue;
    if (preambleCommand.test(line)) {
      preamble.push(line);
      openContinuation = /^open\b/.test(line);
      continue;
    }
    if (publicSectionHeader.test(line)) {
      preamble.push(line);
      openContinuation = false;
      continue;
    }
    if (openContinuation && /^\s+\S/.test(line)) {
      preamble.push(line);
      continue;
    }
    break;
  }
  const body = lines.slice(i);
  const out = body.length ? [...preamble, "", "", ...body] : preamble;
  while (out.length > 1 && /^\s*$/.test(out.at(-1))) out.pop();
  return out.join("\n") + "\n";
}

/** Insert plain top-level `open` lines into a target's preamble. */
export function insertPreambleOpens(source, opens) {
  if (!opens.length) return source;
  const lines = source.split("\n");
  let at = 0;
  if (/^module\b/.test(lines[0] ?? "")) {
    let last = 0;
    let openContinuation = false;
    for (let i = 1; i < lines.length; i++) {
      const line = lines[i];
      if (/^\s*$/.test(line)) continue;
      if (preambleCommand.test(line)) {
        last = i;
        openContinuation = /^open\b/.test(line);
        continue;
      }
      if (publicSectionHeader.test(line)) {
        last = i;
        openContinuation = false;
        continue;
      }
      if (openContinuation && /^\s+\S/.test(line)) {
        last = i;
        continue;
      }
      break;
    }
    at = last + 1;
  } else {
    at = (importEntries(source).at(-1)?.index ?? -1) + 1;
  }
  lines.splice(at, 0, ...opens.flatMap(open => open.split("\n")));
  return lines.join("\n");
}

/** Remove parent directories emptied by deleting an import-only source file. */
export function pruneEmptyParents(dir) {
  const stop = path.resolve(REPO_ROOT);
  let current = path.resolve(dir);
  while (current !== stop && current.startsWith(stop + path.sep)) {
    try {
      if (fs.readdirSync(current).length) return;
      fs.rmdirSync(current);
    } catch {
      return;
    }
    current = path.dirname(current);
  }
}

/** Mentions of `fullName`, ignoring comments and import lines.
 *  `full` is the dotted name. `bare` is the last component (`dickRho`), which
 *  resolves to that declaration inside its namespace or after `open`. `field`
 *  is a projection `.softmax`, which resolves to that declaration only in a
 *  file that imports its defining module directly.
 */
function declarationMentions(source, fullName) {
  const body = String(source)
    .replace(/\/-[\s\S]*?-\//g, " ")
    .replace(/--[^\n]*/g, " ")
    .split("\n")
    .filter(line => !/^\s*(?:(?:public|meta|all)\s+)*import\b/.test(line))
    .join("\n");
  const escaped = fullName.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const field = fullName.slice(fullName.lastIndexOf(".") + 1).replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  return {
    full: new RegExp(`(?<![\\w.])(?:_root_\\.)?${escaped}(?![\\w])`).test(body),
    // Bare last component, not a suffix of `Real.dickRho` or `.dickRho`.
    bare: field !== escaped && new RegExp(`(?<![\\w.])${field}(?![\\w])`).test(body),
    field: new RegExp(`(?<=\\.)${field}(?![\\w])`).test(body),
  };
}

function mentionsDeclaration(source, fullName) {
  const mention = declarationMentions(source, fullName);
  return mention.full || mention.bare || mention.field;
}

// Discovery only: another move may retire a module after git grep or lstat.
// Planned edits still require the exact original file in applyMoveEdits.
export function readCallerCandidate(file, skipSymlinks = true) {
  try {
    if (skipSymlinks && fs.lstatSync(file).isSymbolicLink()) return null;
    return fs.readFileSync(file, "utf8");
  } catch (error) {
    if (error.code === "ENOENT") return null;
    throw error;
  }
}

/**
 * `module` publicly re-exports `sourceModule` (itself, a public import chain,
 * or every import of a legacy file).
 */
export function publicExportLookup(sourceModule, readModule = moduleName => {
  const file = path.join(REPO_ROOT, moduleName.replace(/\./g, "/") + ".lean");
  return readCallerCandidate(file, false) ?? "";
}) {
  // Scope both caches to one move. A later move may change the graph.
  const reaches = new Map([[sourceModule, true]]);
  const edges = new Map();
  return function publiclyReaches(start) {
    if (reaches.has(start)) return reaches.get(start);
    const pending = [start], parents = new Map([[start, null]]);
    while (pending.length) {
      const current = pending.pop();
      if (!edges.has(current)) {
        const text = readModule(current);
        const legacy = !/^\s*module\s*$/m.test(text);
        edges.set(current, importEntries(text).filter(e =>
          !e.prefix.includes("meta") && (legacy || e.prefix === "public import")).map(e => e.module));
      }
      for (const next of edges.get(current)) {
        if (reaches.get(next)) {
          for (let m = current; m !== null; m = parents.get(m)) reaches.set(m, true);
          return true;
        }
        if (reaches.has(next) || parents.has(next)) continue;
        parents.set(next, current);
        pending.push(next);
      }
    }
    // Only an exhausted search proves every visited module unreachable.
    for (const m of parents.keys()) reaches.set(m, false);
    return false;
  };
}

/**
 * Callers that mention `declName` and currently see it through `sourceModule`.
 * Each gains an `import` of `targetModule`. A `module` caller gets
 * `public import`, because a public declaration may only use publicly
 * imported names. A legacy caller gets a plain `import`. The source file
 * itself does not re-export the target.
 */
export function callersNeedingDirectImport(sourceModule, declName, targetModule, skipAbs = []) {
  const field = declName.slice(declName.lastIndexOf(".") + 1);
  // Every accepted mention ends in the field. Match JS \w boundaries in
  // the C locale so a one-letter field does not select nearly every file.
  const simple = /^[A-Za-z0-9_]+$/.test(field);
  const result = spawnSync("git", [
    "grep", "--untracked", "-l", "-z", ...(simple
      ? ["-E", "-e", "(^|[^a-zA-Z0-9_])" + field + "([^a-zA-Z0-9_]|$)"]
      : ["-F", "-e", field || declName]),
    "--", "*.lean", ":(exclude)*.echo.lean",
  ], { cwd: REPO_ROOT, env: { ...process.env, LC_ALL: "C" }, encoding: "utf8", maxBuffer: 20 * 1024 * 1024 });
  if (result.error || ![0, 1].includes(result.status)) {
    throw new Error(`Could not find mentions of ${declName}: ${result.error?.message || result.stderr}`);
  }
  const skip = new Set(skipAbs.map(file => path.resolve(file)));
  const publiclyReaches = publicExportLookup(sourceModule);
  const callers = [];
  for (const file of result.stdout.split("\0").filter(Boolean)) {
    const abs = path.join(REPO_ROOT, file);
    if (skip.has(path.resolve(abs))) continue;
    const original = readCallerCandidate(abs);
    if (original === null) continue;
    const mention = declarationMentions(original, declName);
    if (!mention.full && !mention.bare && !mention.field) continue;
    const imports = importEntries(original).filter(entry => !entry.prefix.includes("meta"));
    const direct = imports.some(entry => entry.module === sourceModule);
    // `.softmax` is also `Matrix.softmax` / `Tensor.softmax`. Count it only in a
    // file that imports the defining module itself, where the projection is
    // `Function.softmax` (`(A i).softmax` in Def/Analysis/Matrix/Softmax.lean).
    // A bare `dickRho` is `Real.dickRho` inside `namespace Real` or after
    // `open Real`; count it when the file can still see the source exports.
    if (!direct && !mention.full && !mention.bare) continue;
    const callerIsModule = /^\s*module\s*$/m.test(original);
    const existing = imports.find(entry => entry.module === targetModule);
    if (existing && (!callerIsModule || existing.prefix === "public import")) continue;
    if (!direct && !imports.some(entry => publiclyReaches(entry.module))) continue;
    const updated = ensureImport(original, targetModule, callerIsModule);
    if (updated === original) continue;
    callers.push({
      abs, file, original, updated,
      module: file.slice(0, -5).replaceAll("/", "."),
    });
  }
  return callers;
}

/**
 * Compose caller edits when import-only source expansion and direct target
 * imports overlap. The expanded caller is the base; a direct caller still
 * needs its target import added afterwards with the caller's required
 * visibility. Keeping one edit per file prevents the original-source expansion
 * from overwriting that target import.
 */
export function mergeCallerEdits(callers, directCallers, targetModule) {
  const directByAbs = new Map(directCallers.map(caller => [path.resolve(caller.abs), caller]));
  const expandedAbs = new Set(callers.map(caller => path.resolve(caller.abs)));
  const merged = callers.map(caller => {
    if (!directByAbs.has(path.resolve(caller.abs))) return caller;
    const callerIsModule = /^\s*module\s*$/m.test(caller.original);
    return {
      ...caller,
      updated: ensureImport(caller.updated, targetModule, callerIsModule),
    };
  });
  for (const caller of directCallers) {
    if (!expandedAbs.has(path.resolve(caller.abs))) merged.push(caller);
  }
  return merged;
}

/** Insert `(public) import <module>` into the leading import block if absent. */
export function ensureImport(source, moduleName, publicly = false) {
  const lines = source.split("\n");
  const imports = importEntries(source);
  const existing = imports.find(entry => entry.module === moduleName && !entry.prefix.includes("meta"));
  if (existing) {
    if (!publicly || existing.prefix.includes("public")) return source;
    lines[existing.index] = existing.line.replace(/^(\s*)import\b/, "$1public import");
    return lines.join("\n");
  }
  const last = imports.at(-1)?.index ?? lines.findIndex(line => /^\s*module\s*$/.test(line));
  lines.splice(last + 1, 0, `${publicly ? "public " : ""}import ${moduleName}`);
  return lines.join("\n");
}

const DECLARATION_NODE = /^Lean(?:Def|Theorem|Lemma|Instance|Structure|Class|Abbrev|Inductive|Syntax|Macro|Initialize|MacroRules|Notation|Infixr|Infixl|Infix|Prefix|Postfix)$/;
const DECLARATION_KEYWORD = /^(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*(?:axiom|example|opaque|coinductive|builtin_initialize)\b/;

/** Detect a declaration nested in an `open … in` / `set_option … in` command. */
function containsDeclaration(node) {
  if (!node || typeof node !== "object") return false;
  const kind = cls(node);
  if (DECLARATION_NODE.test(kind)) return true;
  if (kind !== "LeanToken" && DECLARATION_KEYWORD.test(String(node).trim())) return true;
  if (node.localCommand && containsDeclaration(node.localCommand)) return true;
  return (node.args || []).some(child => containsDeclaration(child));
}

/**
 * Whether deleting the whole file would remove no exported declaration or
 * re-export. Imports, comments, scope markers, and standalone file-local
 * directives (`open`, `set_option`, `variable`, `universe`, `omit`) may remain
 * after the last declaration is moved. A directive with a nested command is
 * still content and therefore blocks retirement.
 */
export function isImportOnly(source, compile = compileForDefPath) {
  const lines = source.split("\n");
  let variableIndent = null;
  for (const node of topChildren(compile(source))) {
    const kind = cls(node);
    if (isCaret(node) || node.is_comment?.()) continue;
    // The parser may emit indented instance binders of a multiline
    // variable command as separate siblings. Never accept a bare bracket
    // outside that command, or an attribute mixed into the binder list.
    const indent = lines[node.line - 1]?.search(/\S/) ?? -1;
    if (variableIndent !== null && indent > variableIndent) {
      const parts = kind === "LeanArgsSpaceSeparated" ? node.args : [node];
      if (parts.length && parts.every(p => cls(p) === "LeanBracket") && !containsDeclaration(node)) continue;
    }
    variableIndent = null;
    if (kind === "LeanImport" || kind === "LeanNamespace" ||
        kind === "LeanSection" || kind === "LeanEnd") continue;
    if (kind === "LeanToken" && String(node).trim() === "module") continue;
    if (kind === "LeanOpen" || kind === "LeanSetOption") {
      if (node.localCommand || node.local || containsDeclaration(node)) return false;
      continue;
    }
    if (kind === "LeanArgsSpaceSeparated") {
      const head = (node.args || []).find(child => !isCaret(child) && !child.is_comment?.());
      const keyword = cls(head) === "LeanToken"
        ? head.text
        : String(head).trim().split(/\s+/)[0];
      if (["variable", "universe", "omit"].includes(keyword) && !containsDeclaration(node)) {
        if (keyword === "variable" && indent >= 0) variableIndent = indent;
        continue;
      }
    }
    return false;
  }
  return true;
}

export function expandedImportPrefix(outer, inner, legacyBridge, legacyCaller) {
  if (legacyCaller) return "import";
  const isPublic = outer.includes("public") && (legacyBridge || inner.includes("public"));
  const isMeta = outer.includes("meta") || inner.includes("meta");
  return (isPublic ? "public " : "") + (isMeta ? "meta " : "") + "import";
}

export function expandImportOnlyModule(module, bridge) {
  const bridgeHeader = moduleHeader(bridge);
  const imports = importEntries(bridge, bridgeHeader);
  if (imports.length !== bridgeHeader.imports.length) return null;
  const { legacy } = bridgeHeader;
  const result = spawnSync("git", [
    "grep", "--untracked", "-l", "-z", "-F", "-e", module, "--", "*.lean", ":(exclude)*.echo.lean",
  ], { cwd: REPO_ROOT, encoding: "utf8", maxBuffer: 20 * 1024 * 1024 });
  if (result.error || ![0, 1].includes(result.status)) {
    throw new Error(`Could not find importers of ${module}: ${result.error?.message || result.stderr}`);
  }

  const callers = [];
  for (const file of result.stdout.split("\0").filter(Boolean)) {
    const abs = path.join(REPO_ROOT, file);
    if (fs.lstatSync(abs).isSymbolicLink()) return null;
    const original = fs.readFileSync(abs, "utf8");
    const header = moduleHeader(original);
    const entries = importEntries(original, header);
    const affected = entries.filter(entry => entry.module === module);
    const byLine = new Map(affected.map(entry => [entry.index, entry]));
    // Keep the bridge when an import uses syntax this rewriter cannot preserve.
    if (header.imports.filter(entry => entry.module === module).length !== affected.length) return null;
    if (!affected.length) continue;

    const key = (prefix, name) => prefix.replace(/\s+/g, " ") + " " + name;
    const present = new Set(entries.filter(entry => entry.module !== module)
      .map(entry => key(entry.prefix, entry.module)));
    const updated = original.split("\n").flatMap((line, index) => {
      const outer = byLine.get(index);
      if (!outer) return [line];
      const rows = [];
      for (const inner of imports) {
        const importText = key(expandedImportPrefix(outer.prefix, inner.prefix, legacy, header.legacy), inner.module);
        if (!present.has(importText)) {
          present.add(importText);
          rows.push(importText + (line.endsWith("\r") ? "\r" : ""));
        }
      }
      const comment = line.indexOf("--", line.indexOf(module) + module.length);
      if (comment !== -1) rows.push(line.slice(comment));
      return rows;
    }).join("\n");
    callers.push({ abs, file, original, updated, module: lakeModuleTarget(file) });
  }
  return callers;
}

/** Direct imports of a repo-local module, or null when it has no file (a leaf). */
function repoLocalImports(moduleName, { publicOnly = false } = {}) {
  // Stop at the Lean/Mathlib boundary — never drill into the libraries.
  if (/^(Lean|Mathlib)(\.|$)/.test(moduleName)) return null;
  const file = path.join(REPO_ROOT, moduleName.replace(/\./g, "/") + ".lean");
  if (!fs.existsSync(file)) return null;
  const source = fs.readFileSync(file, "utf8");
  const legacy = !/^\s*module\s*$/m.test(source);
  return importEntries(source)
    .filter(entry => !publicOnly || (!entry.prefix.includes("meta") &&
      (legacy || entry.prefix === "public import")))
    .map(entry => entry.module);
}

function moduleSourceFor(imports, block) {
  const header = imports.length ? imports.map((m) => `public import ${m}`).join("\n") + "\n" : "";
  return normalizeModuleHeader(`module\n${header}@[expose] public section\n\n${block}\n`);
}

/**
 * Crack-down import minimization: copy the source imports, then repeatedly
 * replace an import with the imports it hides (the `public import`s in its own
 * file) whenever the narrower set still compiles. Descends until an import is a
 * leaf (no repo-local file) or cannot be narrowed without breaking the build.
 * A separate `node scripts/prune_import.js <file>` run can remove unused imports.
 */
export function crackDownImports(seed, block) {
  const dir = fs.mkdtempSync(path.join(REPO_ROOT, "tmp", "crackdown-"));
  const probe = path.join(dir, "Probe.lean");
  const original = moduleSourceFor([...new Set(seed)], block);
  const compiles = text => {
    fs.writeFileSync(probe, text, "utf8");
    return spawnSync("lake", ["env", "lean", "-j", "2", probe], {
      cwd: REPO_ROOT,
      env: LEAN_ENV,
      encoding: "utf8",
      maxBuffer: LEAN_CAPTURE_MAX_BUFFER,
    }).status === 0;
  };
  try {
    const minimized = compiles(original) ? minimizeImports(original, compiles, {
      dependencies: entry => repoLocalImports(entry.module),
    }) : original;
    return importEntries(minimized).map(entry => entry.module);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

/**
 * Move one definition from its source file to the canonical target file.
 *
 * H assumes the source's original imports are sufficient and each is
 * individually necessary. H' requires the move to preserve the source
 * module's observable behavior for callers, including access to its public
 * declarations, instances, notation, and other re-exports.
 *
 * Finalize the target first. Seed it with the source's import statements,
 * preserving modifiers such as `public` and `meta`. If the target exists,
 * retain its imports as well. Append the declaration inside the target's last
 * `namespace … end` block when its full path matches the declaration's
 * namespace; otherwise append a new block (or bare text when unnamespaced).
 * Use crack-down to try replacing imports with
 * narrower dependencies and deleting redundant imports. Accept a change only
 * when the target elaborates, the moved declaration retains its elaborated
 * type and body, and the existing target's behavior is preserved.
 * The comparison allows a relocated `panic!` to report its new module and
 * position. It preserves the message, other literals, and auxiliary declarations.
 *
 * For the source, start with its original imports and remove the moved
 * declaration. Add an import of the finalized target if the remaining source
 * needs it. Use `public import` only when the target does not already export
 * other declarations, so callers can still reach a moved public declaration
 * through the source. When the target is non-empty, do not re-export it:
 * callers that mention the moved declaration import the target directly.
 * Reject an import cycle. Under H, each original import is worth testing for
 * removal because the moved declaration may have been its only consumer, or
 * the target import may now supply what it provided. Accept a deletion only
 * when the remaining source declarations elaborate identically and H' holds.
 * Preserve original re-exports conservatively, and probe that an importing
 * module can still resolve the moved declaration through the source.
 *
 * Repeat the supported import edits to a fixed point. Sufficiency means the
 * elaboration and compatibility checks pass. Individual necessity means
 * removing any one remaining import would fail those checks. Prefer keeping
 * the original source modifiers and order for imports that survive. Validate
 * the final pair in temporary files before writing. The caller probe covers
 * visibility of the moved declaration. H' also covers downstream behavior
 * beyond that probe, so preserve imports whose re-export safety is unknown.
 * If the source becomes import-only, expand its remaining imports at each
 * local caller. Retire the bridge only with a build of the rewritten callers
 * and target. A dry run lists the proposed caller edits.
 *
 * @param {string} filePath
 * @param {string} [defName] Defaults to the first def in source order.
 * @param {{ to?: string, dryRun?: boolean, build?: boolean, buildAll?: boolean, force?: boolean }} [options]
 */
export function moveDef(filePath, defName, options = {}) {
  const abs = path.resolve(filePath);
  const source = fs.readFileSync(abs, "utf8");
  const ast = compileForDefPath(source);
  const { defs, warnings } = defPaths(abs, { source, ast, def: defName, firstDefOnly: defName == null });
  const binderWarning = (warnings || []).find((warning) => warning.includes("[def-binder-command]"));
  if (binderWarning) {
    throw new Error(`${binderWarning}; fix defPath.js warnings before defMove.js`);
  }
  if (defs.length !== 1) {
    if (defName == null) throw new Error(`No classifiable first def in ${filePath}`);
    throw new Error(`--def must match exactly one declaration (matched ${defs.length})`);
  }
  const [info] = defs;
  if (ast.args.some(n => cls(unwrappedCommand(n)) === "LeanTheorem" && unwrappedCommand(n).line === info.line)) {
    if (options.force || options.build === false || options.to != null)
      throw Error("Use theoremMove.js without overrides for a verified canonical theorem move");
    const [checked] = theoremPaths(abs, info.name, {source, ast});
    if (checked.errors.length) throw Error(checked.errors.join(". "));
  }
  if (options.to == null && info.ok) return { moved: false, reason: "already at canonical path", info };
  if (options.to == null && !info.expected) return { moved: false, reason: "could not classify a canonical path", info };

  const children = topChildren(ast);
  const defIndex = children.findIndex((command) => {
    const def = unwrappedCommand(command);
    return isDefLike(def) && def.line === info.line;
  });
  if (defIndex < 0) {
    return { moved: false, reason: `def ${info.name} not found at line ${info.line}`, info };
  }
  let targetRel = info.expected;
  if (options.to != null) {
    const kind = cls(unwrappedCommand(children[defIndex]));
    const root = { LeanDef: "Def", LeanAbbrev: "Abbrev", LeanTheorem: "Theorem" }[kind];
    const parts = options.to.replace(/\.lean$/, "").split(/[./]/);
    if (parts[0] === root) parts.shift();
    if (!root || !parts.length || ["Def", "Abbrev", "Theorem"].includes(parts[0]) ||
        parts.some(part => !/^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u.test(part)))
      throw Error("Invalid --to destination for " + root + ": " + options.to);
    targetRel = [root, ...parts].join("/") + ".lean";
  }
  const targetAbs = path.join(REPO_ROOT, targetRel);
  if (targetAbs === abs) return { moved: false, reason: "target equals source", info };
  const sourceLines = source.split("\n");
  const leadLine = precedingDeclLeadLine(children, defIndex, sourceLines);
  const nextLine = nextSiblingLine(children, defIndex, sourceLines);
  const { startIdx, endIdx, block } = extractDefBlock(source, children[defIndex].line, leadLine, nextLine);
  const created = !fileExists(targetAbs);
  const existingTarget = created ? null : fs.readFileSync(targetAbs, "utf8");
  const targetHasDeclarations = existingTarget != null && !isImportOnly(existingTarget);
  const context = moveContext(children, defIndex, source);
  const hoistOpens = !targetHasDeclarations && context.topOpens.length > 0;
  const bodyOpens = hoistOpens ? context.scopedOpens : context.opens;
  const plainOpens = hoistOpens ? context.topOpens : [];
  const declaration = context.meta ? inheritMeta(block.trimEnd(), info.line - 1 - startIdx) : block.trimEnd();
  const bodyBlock = [
    ...(declaration == null ? ["meta section"] : []),
    ...bodyOpens.map(open => `${open} in`),
    declaration ?? block.trimEnd(),
    ...(declaration == null ? ["end"] : []),
  ].join("\n");
  const trimmedBlock = context.namespace
    ? [`namespace ${context.namespace}`, "", bodyBlock, "", `end ${context.namespace}`].join("\n")
    : bodyBlock;

  const lines = source.split("\n");
  const newSourceLines = collapseBlankRun(
    [...lines.slice(0, startIdx), ...lines.slice(endIdx)],
    startIdx,
  );
  const newSource = newSourceLines.join("\n");

  const tgtModule = lakeModuleTarget(targetRel);
  const srcModule = info.actual.replace(/\.lean$/, "").replace(/\//g, ".");
  const sourceIsModule = /^\s*module\s*$/m.test(source);
  const isPrivate = /\bprivate\s+(?:(?:noncomputable|unsafe|partial|meta)\s+)*(?:def|abbrev|lemma|theorem)\b/.test(block);
  // A public import of a non-empty target would re-export its other declarations
  // to everyone who imports the source. Keep the bridge only when the target
  // has nothing else to expose. Otherwise the source imports the target
  // privately, and only when its remaining text still mentions the declaration.
  const incoming = importEntries(existingTarget ?? "").filter(e => e.module === srcModule);
  const consolidate = incoming.length > 0;
  const retire = !isPrivate && isImportOnly(newSource);
  const partial = consolidate && !retire;
  if (consolidate && (!defName || options.force || options.build === false || isPrivate ||
      !sourceIsModule || incoming.length !== 1 ||
      incoming[0].prefix !== "public import" || importEntries(source).some(e => e.prefix !== "public import")))
    throw Error("Consolidation requires explicit --def, strict builds and public imports");
  if (partial) {
    const siblings = defPaths(abs, { source, ast }).defs;
    if (options.to != null || siblings.length < 2 || siblings.some(d => d.expected !== targetRel))
      throw Error("Partial consolidation requires declarations sharing one canonical destination");
  }
  const alreadyPublic = importEntries(source).some(entry =>
    entry.module === tgtModule && entry.prefix === "public import");
  const publicBridge = sourceIsModule && !isPrivate && (!targetHasDeclarations || consolidate || alreadyPublic);
  const sourceNeedsTarget = mentionsDeclaration(newSource, info.name);
  let sourceWithImport = (publicBridge || sourceNeedsTarget)
    ? ensureImport(newSource, tgtModule, publicBridge)
    : newSource;
  sourceWithImport = normalizeModuleHeader(sourceWithImport);
  let targetSource = existingTarget ?? (sourceIsModule ? "module\n@[expose] public section\n" : "");
  if (consolidate) {
    const expanded = expandImportOnlyModule(srcModule, source)?.find(e => e.abs === targetAbs);
    if (!expanded || expanded.original !== existingTarget) throw Error("Cannot safely expand the destination import");
    targetSource = expanded.updated;
  }
  for (const entry of importEntries(source)) {
    if (entry.module === tgtModule) continue;
    if (moduleDependsOn(entry.module, tgtModule)) continue;
    if (importEntries(targetSource).some(other =>
      other.module === entry.module && other.prefix === entry.prefix)) continue;
    const lines = targetSource.split("\n");
    const last = importEntries(targetSource).at(-1)?.index ??
      lines.findIndex(line => /^\s*module\s*$/.test(line));
    lines.splice(last + 1, 0, entry.line);
    targetSource = lines.join("\n");
  }
  if (plainOpens.length) targetSource = insertPreambleOpens(targetSource, plainOpens);
  // Reuse the target's matching namespace block; a different namespace (for
  // example `Torch.Tensor` against a lone `Tensor`) still gets its own block.
  const namespaceEnd = existingTarget && context.namespace
    ? namespaceEndLine(targetSource, context.namespace)
    : null;
  let merged = namespaceEnd
    ? insertIntoNamespaceBody(targetSource, namespaceEnd, bodyBlock)
    : targetSource.trimEnd() + "\n\n" + trimmedBlock;
  if (consolidate) {
    const lines = targetSource.split("\n");
    const last = importEntries(targetSource).at(-1)?.index ?? 0;
    const at = lines.findIndex((line, i) => i > last && line.trim());
    if (at < 0 || !PUBLIC_SECTION.test(lines[at])) throw Error("Expected public section after destination imports");
    lines.splice(at + 1, 0, "", trimmedBlock);
    merged = lines.join("\n");
  }
  let tgt = normalizeModuleHeader(merged.trimEnd() + "\n");
  // `--force` opts out of elaborated-signature fingerprints (universe-parameter
  // names). It still runs `pruneOpens` and `minimizeImports`, accepting a
  // removal only when the file still compiles, and it still rejects a target
  // that imports the source. The real `lake build` below remains the safety net.
  const forced = !!options.force;
  let prunedUnderForce = false;
  const sourceRel = path.relative(REPO_ROOT, abs);
  if (forced) {
    const verified = minimizeCompiled(
      sourceWithImport, tgt, sourceRel, targetRel,
      { existingTarget, targetModule: tgtModule, original: source, name: info.name },
    );
    sourceWithImport = verified.source;
    tgt = verified.target;
    prunedUnderForce = true;
    if (!options.dryRun) {
      console.error(`warning: --force: skipping elaborated-signature verification for ${info.name}`);
    }
  } else if (!options.dryRun || options.verifyDryRun || consolidate) {
    const verified = verifyMove(
      source, sourceWithImport, tgt, sourceRel, targetRel,
      info.name, existingTarget, tgtModule, consolidate,
    );
    sourceWithImport = verified.source;
    tgt = verified.target;
  }

  let callers = retire
    ? expandImportOnlyModule(srcModule, consolidate ? `module\npublic import ${tgtModule}\n` : sourceWithImport)
    : null;
  if (consolidate && retire) {
    if (!callers?.some(e => e.abs === targetAbs && e.original === existingTarget))
      throw Error("Destination changed or import expansion is unsafe");
    callers = callers.filter(e => e.abs !== targetAbs);
  }
  // Before: caller → target → source. After: caller → source → target.
  // Follow the public bridge until the last declaration moves. Use the normal
  // import expander so visibility, legacy syntax and comments are preserved.
  const bridge = module => `module\npublic import ${module}\n`;
  const sourceCallers = partial ? expandImportOnlyModule(srcModule, bridge(tgtModule)) : [];
  if (!sourceCallers) throw Error("Cannot safely enumerate source importers");
  const directCallers = !isPrivate && sourceIsModule && !publicBridge
    ? callersNeedingDirectImport(srcModule, info.name, tgtModule, [abs, targetAbs])
    : [];
  const targetCallers = consolidate ? expandImportOnlyModule(tgtModule, partial ? bridge(srcModule) : existingTarget) : [];
  if (!targetCallers) throw Error("Cannot safely enumerate existing destination importers");
  const rerouted = partial ? targetCallers.filter(c => c.updated !== c.original) : [];
  const callerEdits = mergeCallerEdits(callers ?? rerouted, directCallers, tgtModule);
  let buildResult = null;
  if (!options.dryRun) {
    const edits = [
      { abs: targetAbs, original: existingTarget, updated: tgt },
      ...callerEdits,
      { abs, original: source, updated: callers ? null : sourceWithImport },
    ];
    applyMoveEdits(edits, () => {
      if (options.build !== false) {
        const modules = [
          ...(callers ? callers.map(caller => caller.module) : [srcModule]),
          ...directCallers.map(caller => caller.module),
          ...targetCallers.map(caller => caller.module),
          ...sourceCallers.map(caller => caller.module),
          tgtModule,
        ];
        const r = spawnSync("lake", options.buildAll ? ["build"] : ["build", ...new Set(modules)], {
          cwd: REPO_ROOT,
          env: LEAN_ENV,
          encoding: "utf8",
          maxBuffer: LEAN_CAPTURE_MAX_BUFFER,
        });
        buildResult = {
          ok: r.status === 0,
          status: r.status,
          output: [r.error?.message, r.stdout, r.stderr].filter(Boolean).join("\n"),
        };
        if ((consolidate || callers || directCallers.length) && !buildResult.ok) {
          throw new Error(`Import expansion failed to build. Restoring the original files.\n${buildResult.output}`);
        }
      }
    });
    if (callers) pruneEmptyParents(path.dirname(abs));
  }

  return {
    moved: true,
    created,
    dryRun: !!options.dryRun,
    ...(forced ? { forced: true } : {}),
    ...(prunedUnderForce ? {
      prunedUnderForce: true,
      targetImports: importEntries(tgt).map(entry => entry.module),
    } : {}),
    info,
    from: path.relative(REPO_ROOT, abs),
    to: targetRel,
    block: trimmedBlock,
    ...(options.dryRun ? { target: tgt, source: sourceWithImport } : {}),
    rerouted: rerouted.map(c => c.file),
    build: buildResult,
    retired: callers !== null,
    callers: callers?.map(caller => caller.file) ?? [],
    directCallers: directCallers.map(caller => caller.file),
    targetCallers: targetCallers.map(caller => caller.file),
  };
}

export function renderMove(report) {
  if (!report.moved) return `move skipped: ${report.reason}`;
  const out = [
    `${report.dryRun ? "[dry-run] " : ""}moved ${report.info.name}${report.forced ? "  (forced)" : ""}`,
    `  from: ${report.from}`,
    `  to:   ${report.to}${report.created ? "  (created)" : ""}`,
    report.build
      ? `  build: ${report.build.ok ? "ok" : "FAILED (" + report.build.status + ")"}`
      : "  build: skipped",
  ];
  if (report.forced) {
    out.push("  verification: skipped (--force)");
  }
  for (const file of report.targetCallers ?? []) out.push(`  check destination caller: ${file}`);
  for (const file of report.rerouted ?? []) out.push(`  ${report.dryRun ? "would route" : "routed"} through residual source: ${file}`);
  if (report.prunedUnderForce) {
    out.push("  imports: pruned under --force");
    out.push(`  target imports: ${report.targetImports?.length ? report.targetImports.join(", ") : "(none)"}`);
  }
  if (report.retired) {
    out.push(`  ${report.dryRun ? "would retire" : "retired"} import-only source`);
    for (const caller of report.callers) out.push(`  ${report.dryRun ? "would expand" : "expanded"} imports in ${caller}`);
  }
  for (const caller of report.directCallers || []) {
    out.push(`  ${report.dryRun ? "would import target directly in" : "imported target directly in"} ${caller}`);
  }
  for (const p of report.prune || []) {
    out.push(`  imports[${p.file}]: ${p.ok ? "pruned" : "prune FAILED (" + p.status + ")"}`);
  }
  return out.join("\n");
}

function cli() {
  const options = new Map();
  let file;
  const argv = process.argv.slice(2);
  try {
    for (let i = 0; i < argv.length; i++) {
      const arg = argv[i];
      if (arg === "--dry-run" || arg === "--no-build" || arg === "--build-all" || arg === "--force") {
        options.set(arg, true);
      } else if (arg === "--def" || arg === "--to") {
        const value = argv[++i];
        if (!value || value.startsWith("-")) throw new Error(arg + " requires a value");
        options.set(arg, value);
      } else if (arg.startsWith("-") || file) throw new Error(`Unexpected argument: ${arg}`);
      else file = arg;
    }
    if (!file) {
      throw new Error(
        "Usage: node scripts/defMove.js [--def <name>] [--to <Module.Path>] [--dry-run|--no-build|--build-all|--force] <file.lean>\nWithout --def, move only the first def in source order.",
      );
    }
    const defName = options.get("--def");
    const report = moveDef(file, defName, {
      to: options.get("--to"),
      dryRun: options.has("--dry-run"),
      build: !options.has("--no-build"),
      buildAll: options.has("--build-all"),
      force: options.has("--force"),
    });
    console.log(renderMove(report));
    const benignSkip =
      report.reason === "already at canonical path" || report.reason === "target equals source";
    if (report.moved && (!report.build || report.build.ok)) process.exitCode = 0;
    else if (benignSkip) process.exitCode = 0;
    else process.exitCode = 1;
    if (report.build && !report.build.ok) {
      console.error(report.build.output.split("\n").slice(-30).join("\n"));
    }
  } catch (e) {
    console.error(e.message || e);
    process.exitCode = 1;
  }
}

const isMain =
  process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();

