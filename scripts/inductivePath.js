/**
 * Canonical path label of a Lean `inductive` declaration:
 *
 *   Inductive.<namespace>.<TypeName>.<Ctor0><Field0><Field1>….<Ctor1><Field0>…
 *
 * The namespace is taken only from the declaration's actual enclosing
 * `namespace` command (or an explicit override); library folders and `open`
 * commands do not supply namespaces. A top-level declaration therefore has an
 * empty namespace and uses `Inductive.<TypeName>…`. Each constructor component
 * is the constructor name followed by the type tokens of its fields in source
 * order, e.g. `LeanMethod (name : Name) (idx : Nat)` → `LeanMethodNameNat`.
 *
 * Usage:
 *   node scripts/inductivePath.js [--json|--table] [--inductive <name>] <file.lean>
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
  laurentNotationWarnings,
  namespaceName,
  unwrappedCommand,
} from "./defPath.js";

const ROOT = "Inductive";
const TRIVIA = new Set([
  "LeanLineComment",
  "LeanBlockComment",
  "LeanCaret",
  "LeanDocString",
]);

function firstTokenText(node) {
  if (!node) return "";
  const kind = cls(node);
  if (kind === "LeanToken") return node.text || "";
  if (TRIVIA.has(kind) || kind === "LeanDecorator") return "";
  for (const child of node.args || []) {
    const text = firstTokenText(child);
    if (text) return text;
  }
  return "";
}

function findFirst(node, kind) {
  if (!node || typeof node !== "object") return null;
  if (cls(node) === kind) return node;
  for (const child of node.args || []) {
    const found = findFirst(child, kind);
    if (found) return found;
  }
  return null;
}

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
  if (kind === "LeanToken") return node.text && node.text !== "_" ? [node.text] : [];
  if (kind === "LeanStatements" || isGroup(node)) {
    return (node.args || []).flatMap(binderNames);
  }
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

function headerBinderNames(whereNode) {
  const names = [];
  function visit(node) {
    if (!node || typeof node !== "object") return;
    const binder = parseBinderGroup(node);
    if (binder) {
      names.push(...binder.names);
      return;
    }
    if (TRIVIA.has(cls(node))) return;
    for (const child of node.args || []) visit(child);
  }
  if (whereNode) {
    for (const child of whereNode.args || []) visit(child);
  }
  return names;
}

function peelArrowFields(typeNode, fields, bound) {
  let current = typeNode;
  for (;;) {
    current = unwrapSingleton(current);
    if (cls(current) !== "Lean_rightarrow") return;
    const [domain, codomain] = current.args || [];
    if (!domain) return;
    const binder = parseBinderGroup(domain);
    if (binder) {
      const token = classNameOfType(binder.typeNode, [...bound]);
      for (let i = 0; i < binder.count; i++) fields.push(token);
      for (const name of binder.names) bound.add(name);
    } else {
      fields.push(classNameOfType(domain, [...bound]));
    }
    current = codomain;
  }
}

function collectFieldNodes(node, fields, bound, state) {
  if (!node || typeof node !== "object") return;
  const kind = cls(node);
  if (TRIVIA.has(kind)) return;
  if (kind === "LeanParenthesis" || kind === "LeanBrace" || kind === "LeanBracket") {
    const binder = parseBinderGroup(node);
    if (binder) {
      const token = classNameOfType(binder.typeNode, [...bound]);
      for (let i = 0; i < binder.count; i++) fields.push(token);
      for (const name of binder.names) bound.add(name);
    }
    return;
  }
  if (kind === "LeanColon") {
    peelArrowFields(node.args?.[1], fields, bound);
    return;
  }
  if (isGroup(node)) {
    for (const child of node.args || []) {
      if (!state.sawName && cls(child) === "LeanToken") {
        state.sawName = true;
        continue;
      }
      collectFieldNodes(child, fields, bound, state);
    }
    return;
  }
  if (kind === "LeanToken") {
    if (!state.sawName) {
      state.sawName = true;
      return;
    }
    fields.push(classNameOfType(node, [...bound]));
    return;
  }
  fields.push(classNameOfType(node, [...bound]));
}

function collectConstructorSignatures(node, headerBound, out = []) {
  if (!node || typeof node !== "object") return out;
  if (cls(node) === "LeanBar") {
    const name = firstTokenText(node);
    if (name) {
      const fields = [];
      const bound = new Set(headerBound);
      const state = { sawName: false };
      for (const child of node.args || []) {
        collectFieldNodes(child, fields, bound, state);
      }
      out.push({ name, fields });
    }
    return out;
  }
  for (const child of node.args || []) collectConstructorSignatures(child, headerBound, out);
  return out;
}

/** Type name and signed constructors of one `LeanInductive` node. */
export function inductiveSignature(node) {
  if (!node) return null;
  const where = findFirst(node, "LeanWhere");
  const equations = findFirst(node, "LeanDeclarationEquations");
  const header = where || equations || node;
  const typeName = firstTokenText(header);
  const bound = headerBinderNames(where);
  const constructorSignatures = collectConstructorSignatures(node, bound);
  if (!typeName) return null;
  return {
    typeName,
    constructors: constructorSignatures.map((entry) => entry.name),
    constructorSignatures,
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
      if (cls(command) === "LeanInductive") visit(command, stack.filter(Boolean));
    }
  }
}

/** `Inductive.Lean.ExprWithAttr.LeanFunctionName.…` for one signature. */
export function suggestedInductivePath(namespace, signature) {
  if (!signature?.typeName) return null;
  const ns = String(namespace ?? "").split(".").filter(Boolean);
  const constructorSignatures = signature.constructorSignatures ||
    (signature.constructors || []).map((name) => ({ name, fields: [] }));
  const components = constructorSignatures.map((entry) => `${entry.name}${entry.fields.join("")}`);
  const parts = [ROOT, ...ns, signature.typeName, ...components];
  return {
    namespace: ns.join("."),
    typeName: signature.typeName,
    constructors: signature.constructors || constructorSignatures.map((entry) => entry.name),
    constructorSignatures,
    path: parts.join("."),
    expected: parts.join("/") + ".lean",
  };
}

/**
 * Every `inductive` declaration in a Lean file with its canonical path label.
 *
 * @param {string} filePath
 * @param {{ source?: string, inductive?: string, namespace?: string, root?: string }} [options]
 * @returns {{ inductives: object[] }}
 */
export function inductivePaths(filePath, options = {}) {
  const abs = path.resolve(filePath);
  const source = options.source != null
    ? String(options.source)
    : fs.readFileSync(abs, "utf8");
  const ast = compileForDefPath(blankLeanComments(source));
  const actual = path.relative(options.root || REPO_ROOT, abs).replace(/\\/g, "/");
  const inductives = [];
  walkModule(ast, (node, enclosing) => {
    const signature = inductiveSignature(node);
    if (!signature) return;
    const namespace = options.namespace || enclosing.join(".");
    const name = namespace ? `${namespace}.${signature.typeName}` : signature.typeName;
    if (options.inductive && options.inductive !== name && options.inductive !== signature.typeName) {
      return;
    }
    const suggestion = suggestedInductivePath(namespace, signature);
    if (!suggestion) return;
    inductives.push({
      name,
      ...declarationWarnings(node, name, laurentNotationWarnings(node)),
      line: node.line,
      namespace: suggestion.namespace,
      typeName: signature.typeName,
      constructors: signature.constructors,
      constructorSignatures: signature.constructorSignatures,
      path: suggestion.path,
      expected: suggestion.expected,
      actual,
    });
  });
  return { inductives };
}

/** Canonical path label for one inductive declaration (by full or short name). */
export function inductivePath(filePath, inductiveName, options = {}) {
  const { inductives } = inductivePaths(filePath, { ...options, inductive: inductiveName });
  if (!inductives.length) throw new Error(`No inductive named ${inductiveName} in ${filePath}`);
  return inductives[0];
}

function renderTable(inductives) {
  const cell = (value) => String(value ?? "—").replace(/\|/g, "\\|").replace(/[\r\n]+/g, " ");
  return [
    "| inductive | namespace | path |",
    "| --- | --- | --- |",
    ...inductives.map((entry) =>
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
      } else if (arg === "--inductive" || arg === "--namespace") {
        const value = argv[++i];
        if (!value || value.startsWith("-")) throw new Error(`${arg} requires a value`);
        options.set(arg, value);
      } else if (arg.startsWith("-") || file) throw new Error(`Unexpected argument: ${arg}`);
      else file = arg;
    }
    if (!file) {
      throw new Error(
        "Usage: node scripts/inductivePath.js [--json|--table] [--inductive <name>] [--namespace <ns>] <file.lean>",
      );
    }
    const { inductives } = inductivePaths(file, {
      inductive: options.get("--inductive"),
      namespace: options.get("--namespace"),
    });
    if (!options.has("--json")) printPathWarnings(inductives);
    if (options.has("--json")) console.log(JSON.stringify({ inductives }, null, 2));
    else if (options.has("--table")) console.log(renderTable(inductives));
    else console.log(inductives.map((entry) => entry.path).join("\n"));
  } catch (e) {
    console.error(e.message || e);
    process.exitCode = 1;
  }
}

const isMain =
  process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();
