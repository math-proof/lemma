/**
 * Canonical path label of a Lean `class` declaration:
 *
 *   Class.<namespace>.<ClassName>.<Arg1>.<Arg2>…
 *
 * The namespace may be empty for a top-level declaration; an explicit enclosing
 * `namespace` declaration supplies it. Parameters are encoded in source order
 * by their type class tokens:
 *
 *   namespace Vector
 *   class Dot (α : Type u) (β : Type v) (γ : outParam (Type w)) where
 *
 * gives `Class.Vector.Dot.Type.Type.OutParamType`. A top-level `Dot` gives
 * `Class.Dot.Type.Type.OutParamType`.
 *
 * Usage:
 *   node scripts/classPath.js [--json|--table] [--class <name>] [--namespace <ns>] <file.lean>
 */
import fs from "node:fs";
import { declarationWarnings, printPathWarnings } from "./lint/declarationAttribute.js";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { REPO_ROOT } from "../server/lean/modulePath.js";
import { cls } from "./lemmaSection.js";
import {
  classNameOfType,
  compileForDefPath,
  laurentNotationWarnings,
  namespaceName,
  unwrappedCommand,
} from "./defPath.js";

const ROOT = "Class";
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

function headerName(node) {
  const kind = cls(node);
  if (kind === "LeanToken") return (node.text || "").trim();
  if (kind === "LeanProperty" || kind === "LeanGet") {
    return (node.args || []).map(headerName).filter(Boolean).join(".");
  }
  return String(node || "").trim();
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
  if (kind === "LeanBracket") {
    return { names: [], typeNode: inner, count: 1 };
  }
  return null;
}

function collectHeader(node, state) {
  if (!node || typeof node !== "object" || state.stopped) return;
  const kind = cls(node);
  if (TRIVIA.has(kind) || kind === "LeanDecorator") return;
  if (kind === "LeanToken") {
    const text = (node.text || "").trim();
    if (!state.nameNode) state.nameNode = node;
    else if (text === "extends") state.stopped = true;
    return;
  }
  if (kind === "LeanProperty" || kind === "LeanGet") {
    if (!state.nameNode) state.nameNode = node;
    return;
  }
  const binder = parseBinderGroup(node);
  if (binder) {
    if (state.nameNode) state.binders.push(binder);
    return;
  }
  if (isGroup(node)) {
    for (const child of node.args || []) {
      collectHeader(child, state);
      if (state.stopped) break;
    }
    return;
  }
  for (const child of node.args || []) collectHeader(child, state);
}

function classDeclarationHeader(node) {
  const args = node.args || [];
  const where = args.find((a) => cls(a) === "LeanWhere");
  let header = where?.args?.[0] ?? null;
  if (!header) {
    header = args.find((a) =>
      cls(a) === "LeanColon" || cls(a) === "LeanToken" ||
      cls(a) === "LeanProperty" || cls(a) === "LeanGet" || isGroup(a)) ?? null;
  }
  if (cls(header) === "LeanColon") header = header.args?.[0] ?? null;
  return header || null;
}

/** Name and parameter type tokens of one `LeanClass` node. */
export function classSignature(node) {
  if (!node || cls(node) !== "LeanClass") return null;
  const declaration = classDeclarationHeader(node);
  if (!declaration) return null;
  const state = { nameNode: null, binders: [], stopped: false };
  collectHeader(declaration, state);
  if (!state.nameNode) return null;
  const typeName = headerName(state.nameNode);
  if (!typeName) return null;
  const bound = state.binders.flatMap((binder) => binder.names);
  const parameters = state.binders.flatMap((binder) => {
    const token = classNameOfType(binder.typeNode, bound);
    return Array.from({ length: binder.count }, () => token);
  });
  return { typeName, parameters };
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
      if (cls(command) === "LeanClass") visit(command, stack.filter(Boolean));
    }
  }
}

/** `Class.Vector.Dot.Type.Type.OutParamType` for one signature. */
export function suggestedClassPath(namespace, signature) {
  const nameParts = String(signature?.typeName ?? "").split(".").filter(Boolean);
  if (!nameParts.length) return null;
  const nsParts = String(namespace ?? "").split(".").filter(Boolean);
  const fullNamespace = [...nsParts, ...nameParts.slice(0, -1)];
  const typeName = nameParts.at(-1);
  if (!typeName) return null;
  const parameters = signature.parameters || [];
  const parts = [ROOT, ...fullNamespace, typeName, ...parameters];
  return {
    namespace: fullNamespace.join("."),
    typeName,
    parameters,
    path: parts.join("."),
    expected: parts.join("/") + ".lean",
  };
}

/**
 * Every `class` declaration in a Lean file with its canonical path label.
 *
 * @param {string} filePath
 * @param {{ source?: string, class?: string, namespace?: string, root?: string }} [options]
 * @returns {{ classes: object[] }}
 */
export function classPaths(filePath, options = {}) {
  const abs = path.resolve(filePath);
  const source = options.source != null
    ? String(options.source)
    : fs.readFileSync(abs, "utf8");
  const ast = compileForDefPath(source);
  const actual = path.relative(options.root || REPO_ROOT, abs).replace(/\\/g, "/");
  const classes = [];
  walkModule(ast, (node, enclosing) => {
    const signature = classSignature(node);
    if (!signature) return;
    const baseNamespace = options.namespace || enclosing.join(".");
    const suggestion = suggestedClassPath(baseNamespace, signature);
    if (!suggestion) return;
    const name = [suggestion.namespace, suggestion.typeName].filter(Boolean).join(".");
    if (options.class && options.class !== name &&
        options.class !== suggestion.typeName && options.class !== signature.typeName) {
      return;
    }
    classes.push({
      name,
      ...declarationWarnings(node, name, laurentNotationWarnings(node)),
      line: node.line,
      namespace: suggestion.namespace,
      typeName: suggestion.typeName,
      parameters: suggestion.parameters,
      path: suggestion.path,
      expected: suggestion.expected,
      actual,
    });
  });
  return { classes };
}

/** Canonical path label for one class declaration (by full or short name). */
export function classPath(filePath, className, options = {}) {
  const { classes } = classPaths(filePath, { ...options, class: className });
  if (!classes.length) throw new Error(`No class named ${className} in ${filePath}`);
  return classes[0];
}

function renderTable(classes) {
  const cell = (value) => String(value ?? "—").replace(/\|/g, "\\|").replace(/[\r\n]+/g, " ");
  return [
    "| class | namespace | path |",
    "| --- | --- | --- |",
    ...classes.map((entry) =>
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
      } else if (arg === "--class" || arg === "--namespace") {
        const value = argv[++i];
        if (!value || value.startsWith("-")) throw new Error(`${arg} requires a value`);
        options.set(arg, value);
      } else if (arg.startsWith("-") || file) throw new Error(`Unexpected argument: ${arg}`);
      else file = arg;
    }
    if (!file) {
      throw new Error(
        "Usage: node scripts/classPath.js [--json|--table] [--class <name>] [--namespace <ns>] <file.lean>",
      );
    }
    const { classes } = classPaths(file, {
      class: options.get("--class"),
      namespace: options.get("--namespace"),
    });
    if (!options.has("--json")) printPathWarnings(classes);
    if (options.has("--json")) console.log(JSON.stringify({ classes }, null, 2));
    else if (options.has("--table")) console.log(renderTable(classes));
    else console.log(classes.map((entry) => entry.path).join("\n"));
  } catch (e) {
    console.error(e.message || e);
    process.exitCode = 1;
  }
}

const isMain =
  process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();
