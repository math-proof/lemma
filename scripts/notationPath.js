/**
 * Canonical module path of a Lean notation-family declaration:
 *
 *   Notation/<Kind>/<Target>.lean
 *
 * `<Kind>` is the capitalized declaration keyword (`Notation`, `Infixr`,
 * `Infixl`, `Infix`, `Prefix`, `Postfix`). `<Target>` is the RHS JSON
 * fingerprint head, falling back to the syntactic head when the fingerprint
 * has no named component:
 *
 *   infixr:72 (name := termDot) " ⬝ " => Dot.dot
 *     -> Notation/Infixr/Dot.lean
 *
 * The optional `(name := …)` identifier is recorded for filtering but is not
 * part of the path. Enclosing namespaces do not contribute either: the path is
 * classified by notation kind and RHS target.
 *
 * Usage:
 *   node scripts/notationPath.js [--json|--table] [--notation <name>] [--kind <kind>] <file.lean>
 */
import fs from "node:fs";
import { declarationWarnings, printPathWarnings } from "./lint/declarationAttribute.js";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { REPO_ROOT } from "../server/lean/modulePath.js";
import { cls, unwrapParen } from "./lemmaSection.js";
import {
  compileForDefPath,
  laurentNotationWarnings,
  namespaceName,
  unwrappedCommand,
} from "./defPath.js";

const ROOT = "Notation";
const TRIVIA = new Set([
  "LeanLineComment",
  "LeanBlockComment",
  "LeanCaret",
  "LeanDocString",
]);
const KEYWORD_BY_CLASS = {
  LeanNotation: "notation",
  LeanInfixr: "infixr",
  LeanInfixl: "infixl",
  LeanInfix: "infix",
  LeanPrefix: "prefix",
  LeanPostfix: "postfix",
};
const KIND_BY_KEYWORD = {
  notation: "Notation",
  infixr: "Infixr",
  infixl: "Infixl",
  infix: "Infix",
  prefix: "Prefix",
  postfix: "Postfix",
};

function meaningful(nodes) {
  return (nodes || []).filter((node) => node && !TRIVIA.has(cls(node)));
}

function isGroup(node) {
  const kind = cls(node);
  return kind === "LeanArgsSpaceSeparated" || kind === "LeanArgsNewLineSeparated" ||
    kind === "LeanArgsIndented" || kind === "LeanStatements";
}

function firstTokenText(node) {
  if (!node || typeof node !== "object") return "";
  const kind = cls(node);
  if (kind === "LeanToken") return node.text || "";
  if (TRIVIA.has(kind) || kind === "LeanDecorator") return "";
  for (const child of node.args || []) {
    const text = firstTokenText(child);
    if (text) return text;
  }
  return "";
}

function plainText(node) {
  if (!node) return "";
  if (cls(node) === "LeanToken") return (node.text || "").trim();
  return String(node).trim();
}

function isValidComponent(text) {
  return typeof text === "string" && /^[\p{L}_][\p{L}\p{N}_']*$/u.test(text);
}

function pascalComponent(text) {
  const raw = String(text ?? "").trim();
  if (!raw) return null;
  const last = raw.split(".").pop() || "";
  const component = last
    .split("_")
    .filter(Boolean)
    .map((part) => part.charAt(0).toUpperCase() + part.slice(1))
    .join("");
  return isValidComponent(component) ? component : null;
}

/** `(name := termDot)` on the declaration's syntax side. */
function findNameOption(node) {
  let found = null;
  function visit(current) {
    if (!current || typeof current !== "object" || found) return;
    if (cls(current) === "LeanAssign") {
      const [left, right] = current.args || [];
      if (cls(left) === "LeanToken" && left.text === "name") {
        const value = plainText(right);
        if (value) {
          found = value;
          return;
        }
      }
    }
    for (const child of current.args || []) visit(child);
  }
  visit(node);
  return found;
}

/** First named component of `rhs.toJSON()` (`Dot.dot` → `{"Dot":[]}` → `Dot`). */
function fingerprintTarget(rhs) {
  let json;
  try {
    json = rhs?.toJSON?.();
  } catch {
    return null;
  }
  if (!json || typeof json !== "object" || Array.isArray(json)) return null;
  const key = Object.keys(json).find(isValidComponent);
  return key || null;
}

/** Syntactic fallback when the JSON fingerprint has no named head (`_`, `$1`, …). */
function syntacticTarget(node) {
  let current = node;
  for (;;) {
    if (!current || typeof current !== "object") return null;
    const kind = cls(current);
    if (TRIVIA.has(kind)) return null;
    if (kind === "LeanProperty") {
      const token = typeof current.pathToken === "string" ? current.pathToken : "";
      if (isValidComponent(token)) return token;
      return pascalComponent(current.fieldName || "");
    }
    if (kind === "LeanToken") return pascalComponent(current.text);
    if (kind === "LeanDoubleQuotes") return null;
    if (kind === "LeanParenthesis" || kind === "LeanBrace" || kind === "LeanBracket" ||
        isGroup(current)) {
      const children = meaningful(current.args);
      if (!children.length) return null;
      current = children[0];
      continue;
    }
    const first = firstTokenText(current);
    if (first) return pascalComponent(first);
    const text = String(current).trim();
    return text ? pascalComponent(text.split(/\s+/)[0]) : null;
  }
}

function rhsTarget(rhs) {
  return fingerprintTarget(rhs) || syntacticTarget(unwrapParen(rhs));
}

/** Keyword, kind, optional name, and RHS target of one notation declaration. */
export function notationSignature(node) {
  if (!node) return null;
  const kindName = cls(node);
  if (!Object.hasOwn(KEYWORD_BY_CLASS, kindName)) return null;
  const assignment = node.assignment;
  if (!assignment) return null;
  const lhs = assignment.lhs ?? assignment.args?.[0];
  const rhs = assignment.rhs ?? assignment.args?.[1];
  if (!rhs) return null;
  const keyword = KEYWORD_BY_CLASS[kindName];
  return {
    keyword,
    kind: KIND_BY_KEYWORD[keyword],
    name: findNameOption(lhs),
    target: rhsTarget(rhs),
  };
}

/** `Notation.Infixr.Dot` and `Notation/Infixr/Dot.lean` for one signature. */
export function suggestedNotationPath(signature) {
  if (!signature?.kind || !signature?.target) return null;
  const parts = [ROOT, signature.kind, signature.target];
  return {
    keyword: signature.keyword,
    kind: signature.kind,
    name: signature.name ?? null,
    target: signature.target,
    path: parts.join("."),
    expected: parts.join("/") + ".lean",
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
      if (Object.hasOwn(KEYWORD_BY_CLASS, cls(command))) visit(command, stack.filter(Boolean));
    }
  }
}

function label(entry) {
  return entry.name || `${entry.keyword}:${entry.target || "?"}@${entry.line}`;
}

/**
 * Every notation-family declaration in a Lean file with its canonical path.
 *
 * @param {string} filePath
 * @param {{ source?: string, notation?: string, kind?: string, root?: string }} [options]
 * @returns {{ notations: object[], ok: boolean }}
 */
export function notationPaths(filePath, options = {}) {
  const abs = path.resolve(filePath);
  const source = options.source != null
    ? String(options.source)
    : fs.readFileSync(abs, "utf8");
  const ast = compileForDefPath(source);
  const actual = path.relative(options.root || REPO_ROOT, abs).replace(/\\/g, "/");
  const notations = [];
  walkModule(ast, (node, enclosing) => {
    const signature = notationSignature(node);
    if (!signature) return;
    const suggestion = suggestedNotationPath(signature);
    const entry = {
      name: signature.name,
      ...declarationWarnings(node, signature.name, laurentNotationWarnings(node)),
      keyword: signature.keyword,
      kind: signature.kind,
      target: suggestion?.target ?? signature.target ?? null,
      line: node.line,
      namespace: enclosing.join("."),
      path: suggestion?.path ?? null,
      expected: suggestion?.expected ?? null,
      actual,
      ok: !!suggestion && suggestion.expected === actual,
    };
    if (options.notation) {
      const labelText = label(entry);
      const candidates = [
        entry.name,
        entry.target,
        entry.keyword,
        labelText,
        entry.path,
        entry.expected,
      ];
      if (!candidates.includes(options.notation)) return;
    }
    if (options.kind) {
      const wanted = String(options.kind).toLowerCase();
      if (entry.kind.toLowerCase() !== wanted && entry.keyword.toLowerCase() !== wanted) return;
    }
    notations.push(entry);
  });
  return { notations, ok: notations.every((entry) => entry.ok) };
}

/** Canonical path for one notation declaration (by name, target, or label). */
export function notationPath(filePath, notationName, options = {}) {
  const { notations } = notationPaths(filePath, { ...options, notation: notationName });
  if (!notations.length) throw new Error(`No notation named ${notationName} in ${filePath}`);
  return notations[0];
}

function renderTable(notations) {
  const cell = (value) => String(value ?? "—").replace(/\|/g, "\\|").replace(/[\r\n]+/g, " ");
  return [
    "| notation | kind | target | expected | actual | verdict |",
    "| --- | --- | --- | --- | --- | --- |",
    ...notations.map((entry) =>
      `| ${cell(label(entry))} | ${cell(entry.kind)} | ${cell(entry.target)} | ` +
      `${cell(entry.expected)} | ${cell(entry.actual)} | ${entry.ok ? "√" : "×"} |`),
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
      } else if (arg === "--notation" || arg === "--kind") {
        const value = argv[++i];
        if (!value || value.startsWith("-")) throw new Error(`${arg} requires a value`);
        options.set(arg, value);
      } else if (arg.startsWith("-") || file) throw new Error(`Unexpected argument: ${arg}`);
      else file = arg;
    }
    if (!file) {
      throw new Error(
        "Usage: node scripts/notationPath.js [--json|--table] [--notation <name>] [--kind <kind>] <file.lean>",
      );
    }
    const report = notationPaths(file, {
      notation: options.get("--notation"),
      kind: options.get("--kind"),
    });
    if (!options.has("--json")) printPathWarnings(report.notations);
    if (options.has("--json")) console.log(JSON.stringify(report, null, 2));
    else if (options.has("--table")) console.log(renderTable(report.notations));
    else console.log(report.notations.map((entry) => entry.expected || "(could not classify)").join("\n"));
    if (!report.ok) process.exitCode = 1;
  } catch (e) {
    console.error(e.message || e);
    process.exitCode = 1;
  }
}

const isMain =
  process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();
