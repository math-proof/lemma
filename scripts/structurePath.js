/**
 * Canonical path label of a Lean `structure` declaration:
 *
 *   Structure.<namespace>.<TypeName>.<Field0Type>.<Field1Type>…
 *
 * A structure is a single-constructor inductive whose constructor is `mk`;
 * because `mk` is automatic and constant across structures, it is omitted from
 * the path. Each declared field's type is encoded as its own dot-separated
 * component in source order. The namespace is taken only from the
 * declaration's actual enclosing `namespace` command (or an explicit
 * override); library folders and `open` commands do not supply namespaces. A
 * top-level declaration therefore has an empty namespace and uses
 * `Structure.<TypeName>…`.
 *
 * `extends` parents are exposed by the parser in the declaration header, not
 * as expanded inherited fields. Each parent expression contributes its class
 * token as a leading component before the declared field-type components,
 * matching the order in which Lean's generated constructor places inherited
 * fields; inherited fields themselves are not expanded because the parent may
 * be defined elsewhere.
 *
 * Usage:
 *   node scripts/structurePath.js [--json|--table] [--structure <name>] <file.lean>
 */
import fs from "node:fs";
import { declarationWarnings, printPathWarnings } from "./lint/declarationAttribute.js";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { REPO_ROOT } from "../server/lean/modulePath.js";
import { cls } from "./lemmaSection.js";
import { blankLeanComments } from "./lint/scan.js";
import {
  classNameOfType,
  compileForDefPath,
  defSignature,
  laurentNotationWarnings,
  namespaceName,
  unwrappedCommand,
} from "./defPath.js";

const ROOT = "Structure";
const TRIVIA = new Set([
  "LeanLineComment",
  "LeanBlockComment",
  "LeanCaret",
  "LeanDocString",
]);

function meaningful(nodes) {
  return (nodes || []).filter((node) => node && !TRIVIA.has(cls(node)));
}

function isGroup(node) {
  const kind = cls(node);
  return kind === "LeanArgsSpaceSeparated" || kind === "LeanArgsNewLineSeparated" ||
    kind === "LeanArgsIndented" || kind === "LeanStatements";
}

function unwrapSingleton(node) {
  let current = node;
  for (;;) {
    const kind = cls(current);
    if (kind === "LeanParenthesis" || kind === "LeanBrace" || kind === "LeanBracket" || isGroup(current)) {
      const children = meaningful(current.args);
      if (children.length === 1) {
        current = children[0];
        continue;
      }
    }
    break;
  }
  return current;
}

function binderNames(node) {
  if (!node) return [];
  const kind = cls(node);
  if (kind === "LeanToken") {
    const text = (node.text || "").trim();
    return text && text !== "_" ? [text] : [];
  }
  if (isGroup(node)) return (node.args || []).flatMap(binderNames);
  return [];
}

function parseBinderGroup(node) {
  const kind = cls(node);
  if (kind !== "LeanParenthesis" && kind !== "LeanBrace" && kind !== "LeanBracket") return null;
  const inner = unwrapSingleton(meaningful(node.args)[0]);
  if (!inner) return null;
  if (cls(inner) === "LeanColon") {
    const [lhs, typeNode] = inner.args || [];
    if (!typeNode) return null;
    const names = binderNames(lhs);
    return { names, typeNode, count: Math.max(1, names.length) };
  }
  if (kind === "LeanBracket") return { names: [], typeNode: inner, count: 1 };
  return null;
}

function firstName(node) {
  if (!node || typeof node !== "object") return "";
  const kind = cls(node);
  if (kind === "LeanToken") return (node.text || "").trim();
  if (kind === "LeanProperty" || kind === "LeanGet") {
    return (node.args || []).map(firstName).filter(Boolean).join(".");
  }
  if (TRIVIA.has(kind) || kind === "LeanDecorator") return "";
  for (const child of node.args || []) {
    const name = firstName(child);
    if (name) return name;
  }
  return "";
}

function headerBinders(header) {
  const names = [];
  const state = { sawName: false, stopped: false };
  function visit(node) {
    if (!node || typeof node !== "object" || state.stopped) return;
    const kind = cls(node);
    if (TRIVIA.has(kind) || kind === "LeanDecorator") return;
    if (kind === "LeanToken") {
      const text = (node.text || "").trim();
      if (!state.sawName) {
        state.sawName = true;
        return;
      }
      if (text === "extends") state.stopped = true;
      return;
    }
    if (kind === "LeanProperty" || kind === "LeanGet") {
      if (!state.sawName) state.sawName = true;
      return;
    }
    const binder = parseBinderGroup(node);
    if (binder) {
      if (state.sawName) names.push(...binder.names);
      return;
    }
    for (const child of node.args || []) {
      visit(child);
      if (state.stopped) return;
    }
  }
  visit(header);
  return names;
}

function structureAssignment(node) {
  return (node.args || []).find((arg, index) => index > 0 && arg && cls(arg) !== "LeanDecorator") || null;
}

function structureHeader(node) {
  const assignment = structureAssignment(node);
  if (cls(assignment) === "LeanWhere") return assignment.args?.[0] || null;
  return assignment;
}

function directWhere(node) {
  const assignment = structureAssignment(node);
  if (cls(assignment) === "LeanWhere") return assignment;
  return (node.args || []).find((arg) => cls(arg) === "LeanWhere") || null;
}

function leadingIndent(line) {
  const match = String(line).match(/^[\t ]*/);
  return match ? match[0].replace(/\t/g, "    ").length : 0;
}

function isCommentLine(trimmed) {
  return trimmed.startsWith("--") || trimmed.startsWith("/-");
}

function findStructureKeywordLine(lines, node) {
  const start = Math.max(0, (node.line ?? 1) - 1);
  for (let index = start; index < lines.length; index++) {
    if (/\bstructure\b/.test(lines[index])) return index;
  }
  return start;
}

function findWherePosition(lines, keywordLine, whereNode) {
  if (!whereNode) return null;
  const start = Math.max(keywordLine, (whereNode.line ?? keywordLine + 1) - 1);
  for (let index = start; index < lines.length; index++) {
    const match = /\bwhere\b/.exec(lines[index]);
    if (match) return { line: index, column: match.index, endColumn: match.index + match[0].length };
    if (index > start && /^\S/.test(lines[index]) && index > start + 1) break;
  }
  return null;
}

function declarationEndLine(lines, keywordLine, baseIndent) {
  let endLine = keywordLine;
  let inDeriving = false;
  for (let index = keywordLine + 1; index < lines.length; index++) {
    const raw = lines[index];
    const trimmed = raw.trim();
    if (!trimmed) continue;
    const indent = leadingIndent(raw);
    if (inDeriving) {
      if (trimmed.startsWith("deriving") || trimmed.startsWith(",") || indent > baseIndent) {
        endLine = index;
        continue;
      }
      break;
    }
    if (/^deriving\b/.test(trimmed)) {
      endLine = index;
      inDeriving = true;
      continue;
    }
    if (indent <= baseIndent) break;
    endLine = index;
  }
  return endLine;
}

function splitTopLevel(text, separator) {
  const parts = [];
  let depth = 0;
  let start = 0;
  for (let index = 0; index < text.length; index++) {
    const ch = text[index];
    if (ch === "(" || ch === "[" || ch === "{") depth++;
    else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1);
    else if (ch === separator && depth === 0) {
      parts.push(text.slice(start, index));
      start = index + 1;
    }
  }
  parts.push(text.slice(start));
  return parts.map((part) => part.trim()).filter(Boolean);
}

function findTopLevelColon(text) {
  let depth = 0;
  for (let index = 0; index < text.length; index++) {
    const ch = text[index];
    if (ch === "(" || ch === "[" || ch === "{") depth++;
    else if (ch === ")" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1);
    else if (ch === ":" && depth === 0) {
      if (text[index + 1] === "=" || text[index - 1] === ":") continue;
      return index;
    }
  }
  return -1;
}

function startsFieldLine(trimmed) {
  if (trimmed.startsWith("[") && findTopLevelColon(trimmed.slice(1)) >= 0) return true;
  const match = /^(?:@\[[^\]]*\]\s*)*(«[^»]*»|[\p{L}_][\p{L}\p{Nd}_'!?]*)/u.exec(trimmed);
  if (!match) return false;
  return findTopLevelColon(trimmed.slice(match[0].length)) >= 0;
}

function parseFieldSegment(lines) {
  let text = lines.map((line) => line.trim()).filter(Boolean).join(" ");
  if (text.startsWith("[") && text.endsWith("]")) text = text.slice(1, -1).trim();
  const match = /^(?:(?:private|protected)\s+)*(«[^»]*»|[\p{L}_][\p{L}\p{Nd}_'!?]*)/u.exec(text);
  if (!match) return null;
  const name = match[1];
  const colon = findTopLevelColon(text.slice(match[0].length));
  if (colon < 0) return null;
  const typeText = text.slice(match[0].length + colon + 1).trim().replace(/\s+/g, " ");
  if (!typeText) return null;
  return { name, typeText };
}

function collectFields(bodyLines, baseIndent) {
  const lines = bodyLines.filter((line) => {
    const trimmed = line.trim();
    return trimmed && !isCommentLine(trimmed);
  });
  if (!lines.length) return [];
  const fieldIndent = Math.min(...lines.map(leadingIndent));
  const segments = [];
  let current = null;
  for (const line of lines) {
    const trimmed = line.trim();
    const indent = leadingIndent(line);
    if (indent === fieldIndent && startsFieldLine(trimmed)) {
      if (current) segments.push(current);
      current = [line];
    } else if (current) {
      current.push(line);
    }
  }
  if (current) segments.push(current);
  return segments.map(parseFieldSegment).filter(Boolean);
}

function headerTextFor(lines, keywordLine, keywordMatch, wherePos, endLine) {
  const endLineIndex = wherePos ? wherePos.line : endLine;
  const chunks = [];
  for (let index = keywordLine; index <= endLineIndex; index++) {
    const raw = lines[index];
    if (index === keywordLine) {
      const afterKeyword = raw.slice(keywordMatch.index + keywordMatch[0].length);
      chunks.push(wherePos && index === wherePos.line
        ? afterKeyword.slice(0, wherePos.column)
        : afterKeyword);
    } else if (wherePos && index === wherePos.line) {
      chunks.push(raw.slice(0, wherePos.column));
    } else {
      chunks.push(raw);
    }
  }
  return chunks.join("\n");
}

/** Source layout of one `LeanStructure` node: header, body field lines, and end. */
export function structureLayout(source, node) {
  const normalized = String(source).replace(/\r\n/g, "\n");
  const lines = normalized.split("\n");
  const keywordLine = findStructureKeywordLine(lines, node);
  const keywordMatch = /\bstructure\b/.exec(lines[keywordLine]);
  const baseIndent = leadingIndent(lines[keywordLine] || "");
  const whereNode = directWhere(node);
  const wherePos = findWherePosition(lines, keywordLine, whereNode);
  const endLine = declarationEndLine(lines, keywordLine, baseIndent);
  const headerText = headerTextFor(lines, keywordLine, keywordMatch, wherePos, endLine);
  let bodyLines = [];
  let bodyEndLine = null;
  if (wherePos) {
    let derivingLine = null;
    for (let index = wherePos.line + 1; index <= endLine; index++) {
      if (/^deriving\b/.test(lines[index].trim())) {
        derivingLine = index;
        break;
      }
    }
    bodyEndLine = (derivingLine ?? endLine + 1) - 1;
    const rest = lines[wherePos.line].slice(wherePos.endColumn);
    if (rest.trim()) bodyLines.push(" ".repeat(baseIndent + 2) + rest.trim());
    for (let index = wherePos.line + 1; index <= Math.min(bodyEndLine, endLine); index++) {
      bodyLines.push(lines[index]);
    }
  }
  return {
    lines,
    keywordLine,
    keywordMatch,
    baseIndent,
    wherePos,
    headerText,
    endLine,
    bodyLines,
    fields: collectFields(bodyLines, baseIndent),
  };
}

function fallbackTypeToken(typeText) {
  const aliases = { "ℕ": "Nat", "ℤ": "Int", "ℝ": "Real", "ℚ": "Rat", "ℂ": "Complex", "ℝ*": "Hyperreal" };
  const match = /(ℝ\*|«[^»]*»|[\p{L}_][\p{L}\p{Nd}_'!?]*)/u.exec(typeText);
  if (!match) return "Type";
  const token = match[1];
  if (Object.hasOwn(aliases, token)) return aliases[token];
  if (/^(?:Type|Sort)\*?$/.test(token)) return "Type";
  if (/^[^\p{ASCII}]$/u.test(token) && !Object.hasOwn(aliases, token)) return "Type";
  return token;
}

function defReturnNode(ast, wantedName) {
  for (const child of ast.args || []) {
    const declaration = unwrappedCommand(child);
    if (cls(declaration) !== "LeanDef") continue;
    const signature = defSignature(declaration);
    if (signature && (!wantedName || signature.name === wantedName)) return signature.returnNode;
  }
  return null;
}

function compileTypeNodes(entries) {
  if (!entries.length) return [];
  const probeName = (index) => `__structurePathProbe${index}`;
  const probeSource = entries
    .map((entry, index) => `def ${probeName(index)} : ${entry.text} := sorry`)
    .join("\n") + "\n";
  let ast = null;
  try {
    ast = compileForDefPath(probeSource);
  } catch {
    ast = null;
  }
  return entries.map((entry, index) => {
    if (ast) {
      const node = defReturnNode(ast, probeName(index));
      if (node) return node;
    }
    try {
      return defReturnNode(compileForDefPath(`def __structurePathSingle : ${entry.text} := sorry\n`), "__structurePathSingle");
    } catch {
      return null;
    }
  });
}

function classifyEntries(entries, baseBound, bindFieldNames) {
  const nodes = compileTypeNodes(entries);
  const bound = new Set(baseBound);
  return entries.map((entry, index) => {
    const node = nodes[index];
    const token = node ? classNameOfType(node, [...bound]) : fallbackTypeToken(entry.text);
    if (bindFieldNames && entry.name) bound.add(entry.name);
    return token;
  });
}

function extendsParents(headerText, baseBound) {
  const match = /\bextends\b/.exec(headerText);
  if (!match) return [];
  const parentText = headerText.slice(match.index + match[0].length).trim();
  if (!parentText) return [];
  const entries = splitTopLevel(parentText, ",").map((text) => ({ text: text.replace(/\s+/g, " ").trim() }));
  return classifyEntries(entries, baseBound, false);
}

function fieldsOf(layout, headerBound) {
  const entries = layout.fields.map((field) => ({
    name: field.name,
    text: field.typeText,
  }));
  const nodes = compileTypeNodes(entries);
  const bound = new Set(headerBound);
  return entries.map((entry, index) => {
    const node = nodes[index];
    const token = node ? classNameOfType(node, [...bound]) : fallbackTypeToken(entry.text);
    bound.add(entry.name);
    // Anonymous constructors such as .mergeCall belong to one field
    // component. A literal dot would split its module and filesystem paths.
    return token.replace(/\.([a-z])/g, (_, c) => c.toUpperCase()).replaceAll(".", "_");
  });
}

/** Signature components of one `LeanStructure` node. */
export function structureSignature(node, source) {
  if (!node || cls(node) !== "LeanStructure") return null;
  const header = structureHeader(node);
  const typeName = firstName(header);
  if (!typeName) return null;
  const headerBound = headerBinders(header);
  const layout = structureLayout(source, node);
  const parents = extendsParents(layout.headerText, headerBound);
  const fieldNames = layout.fields.map((field) => field.name);
  const fields = fieldsOf(layout, headerBound);
  return {
    typeName,
    headerBound,
    fieldNames,
    parents,
    fields,
    constructorSignatures: [{ name: "mk", fields: [...parents, ...fields] }],
  };
}

function walkModule(ast, visit) {
  const stack = [];
  for (const node of ast.args || []) {
    const kind = cls(node);
    if (kind === "LeanNamespace") {
      stack.push(namespaceName(node));
    } else if (kind === "LeanSection") {
      stack.push("");
    } else if (kind === "LeanEnd") {
      stack.pop();
    } else {
      const command = unwrappedCommand(node);
      if (cls(command) === "LeanStructure") visit(command, stack.filter(Boolean));
    }
  }
}

// Lean 4.35 Init/Meta/Defs.lean: isIdFirst and additional isIdRest characters.
const idFirst = /^[A-Za-z_α-κμ-ωΑ-ΟΡ\u03a2Τ-Ω\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\u{1d49c}-\u{1d59f}À-ÖØ-öø-ſ]$/u;
const idExtra = /^[0-9'!\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c]$/u;

function moduleSegment(raw) {
  const part = raw.replaceAll("?", "Option").replaceAll("@", "").replaceAll("⥤", "Functor")
    .replace(/(Type|Sort)\*/g, "$1").replaceAll("*", "Star").replace(/^(?=\d)/, "Nat");
  if (!part) throw Error("Empty structure module segment in " + JSON.stringify(raw));
  let result = "";
  for (const ch of part) {
    result += idFirst.test(ch) || (result && idExtra.test(ch))
      ? ch : "U" + ch.codePointAt(0).toString(16).toUpperCase();
  }
  return result === "_" ? "Underscore" : result;
}

/** `Structure.UnaryPrefix.Name` for one signature. */
export function suggestedStructurePath(namespace, signature) {
  if (!signature?.typeName) return null;
  const ns = String(namespace ?? "").split(".").filter(Boolean);
  const constructorSignatures = signature.constructorSignatures || [{
    name: "mk",
    fields: [...(signature.parents || []), ...(signature.fields || [])],
  }];
  const components = constructorSignatures.flatMap((entry) => entry.fields);
  // Explicit application (@) is syntax, including inside a composite type.
  const parts = [ROOT, ...ns, signature.typeName, ...components]
    .flatMap(part => part.split(".")).map(moduleSegment);
  // Temporary path convention shared with Def and Instance. Keep Lean names intact.
  const moduleName = parts.join(".").replaceAll("NDArray", "Tensor");
  return {
    namespace: ns.join("."),
    typeName: signature.typeName,
    parents: signature.parents || [],
    fields: signature.fields || [],
    fieldNames: signature.fieldNames || [],
    constructors: constructorSignatures.map((entry) => entry.name),
    constructorSignatures,
    path: moduleName,
    expected: moduleName.replaceAll(".", "/") + ".lean",
  };
}

// Preserve offsets for slicing the original source, including nested field docs.
export function parseStructureSource(source) {
  const docs = [];
  const masked = blankLeanComments(source, docs);
  // A scoped option can absorb the structure and its first field into LeanIn.
  // Hide only wrappers directly attached to structures from the header parser.
  // Keep their original lines for extraction, including intervening docstrings.
  const optionStarts = new Map();
  const lines = masked.split("\n");
  for (let i = 0; i < lines.length; i++) {
    if (!/^\s*(?:(?:public|private|protected|noncomputable)\s+)*structure\s+/.test(lines[i])) continue;
    for (let j = i - 1; j >= 0; j--) {
      if (!lines[j].trim()) continue;
      if (!/^\s*set_option\s+\S+\s+.+?\s+in\s*$/.test(lines[j])) break;
      optionStarts.set(i + 1, j + 1);
      lines[j] = "";
    }
  }
  const headerSource = optionStarts.size ? lines.join("\n") : masked;
  let ast;
  try {
    ast = compileForDefPath(headerSource);
  } catch (error) {
    if (!String(error.message ?? error).includes("LeanArgsIndented.insert_newline")) throw error;
    // Only the header AST is needed here. Field types are parsed separately
    // from the full masked layout, so nested field indentation can be omitted
    // in this retry without changing the field text or sibling line numbers.
    const lines = headerSource.split("\n");
    for (let i = 0; i < lines.length; i++) {
      if (!/^\s*(?:(?:public|private|protected|noncomputable)\s+)*structure\s+/.test(lines[i])) continue;
      const indent = leadingIndent(lines[i]);
      const end = declarationEndLine(lines, i, indent);
      while (i < end && !/\bwhere\s*$/.test(lines[i])) i++;
      if (i < end) {
        lines[++i] = " ".repeat(indent + 2) + "placeholder : Unit";
        while (i < end) lines[++i] = "";
      }
    }
    ast = compileForDefPath(lines.join("\n"));
  }
  return { masked, docs, ast, optionStarts };
}

/**
 * Every `structure` declaration in a Lean file with its canonical path label.
 *
 * @param {string} filePath
 * @param {{ source?: string, structure?: string, namespace?: string, root?: string }} [options]
 * @returns {{ structures: object[] }}
 */
export function structurePaths(filePath, options = {}) {
  const abs = path.resolve(filePath);
  const source = options.source != null
    ? String(options.source)
    : fs.readFileSync(abs, "utf8");
  const { ast, masked } = options.parsed ?? parseStructureSource(source);
  const actual = path.relative(options.root || REPO_ROOT, abs).replace(/\\/g, "/");
  const structures = [];
  walkModule(ast, (node, enclosing) => {
    const signature = structureSignature(node, masked);
    if (!signature) return;
    const namespace = options.namespace || enclosing.join(".");
    const name = namespace ? `${namespace}.${signature.typeName}` : signature.typeName;
    if (options.structure && options.structure !== name && options.structure !== signature.typeName) {
      return;
    }
    const suggestion = suggestedStructurePath(namespace, signature);
    if (!suggestion) return;
    structures.push({
      name,
      ...declarationWarnings(node, name, laurentNotationWarnings(node)),
      line: node.line,
      namespace: suggestion.namespace,
      typeName: signature.typeName,
      parents: signature.parents,
      fields: signature.fields,
      fieldNames: signature.fieldNames,
      constructors: signature.constructors,
      constructorSignatures: signature.constructorSignatures,
      path: suggestion.path,
      expected: suggestion.expected,
      actual,
    });
  });
  return { structures };
}

/** Canonical path label for one structure declaration (by full or short name). */
export function structurePath(filePath, structureName, options = {}) {
  const { structures } = structurePaths(filePath, { ...options, structure: structureName });
  if (!structures.length) throw new Error(`No structure named ${structureName} in ${filePath}`);
  return structures[0];
}

function renderTable(structures) {
  const cell = (value) => String(value ?? "—").replace(/\|/g, "\\|").replace(/[\r\n]+/g, " ");
  return [
    "| structure | namespace | path |",
    "| --- | --- | --- |",
    ...structures.map((entry) =>
      `| ${cell(entry.name)} | ${cell(entry.namespace)} | ${cell(entry.path)} |`),
  ].join("\n");
}

function cli() {
  const options = new Map();
  let file;
  const argv = process.argv.slice(2);
  try {
    for (let i = 0; i < argv.length; i++) {
      const arg = argv[i];
      if (arg === "--json" || arg === "--table") {
        options.set(arg, true);
      } else if (arg === "--structure" || arg === "--namespace") {
        const value = argv[++i];
        if (!value || value.startsWith("-")) throw new Error(`${arg} requires a value`);
        options.set(arg, value);
      } else if (arg.startsWith("-") || file) throw new Error(`Unexpected argument: ${arg}`);
      else file = arg;
    }
    if (!file) {
      throw new Error(
        "Usage: node scripts/structurePath.js [--json|--table] [--structure <name>] [--namespace <ns>] <file.lean>",
      );
    }
    const { structures } = structurePaths(file, {
      structure: options.get("--structure"),
      namespace: options.get("--namespace"),
    });
    if (!options.has("--json")) printPathWarnings(structures);
    if (options.has("--json")) console.log(JSON.stringify({ structures }, null, 2));
    else if (options.has("--table")) console.log(renderTable(structures));
    else console.log(structures.map((entry) => entry.path).join("\n"));
  } catch (e) {
    console.error(e.message || e);
    process.exitCode = 1;
  }
}

const isMain =
  process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();
