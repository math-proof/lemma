/**
 * Canonical module path of a `def`, `lemma`, or `theorem`, and a placement lint
 * for the `Def/` and `Theorem/` trees.
 *
 * The path scheme is
 *
 *   <Root>/ClassType/ReturnType/Arg0Type/Arg1Type/….lean
 *
 * where `<Root>` is `Def` for `def` and `Theorem` for `lemma`/`theorem`.
 *
 * `Arg0Type` is the type of the explicit argument with De Bruijn index 0 (the
 * last explicit argument), `Arg1Type` the type of the one with index 1, and so
 * on. The file name is therefore the highest-index argument (`Arg1Type` for a
 * two-argument declaration, `ReturnType` when there is no extra argument).
 *
 * ClassType is the first explicit argument whose type belongs to the namespace
 * the function is defined in; it takes the first path component and is not
 * repeated among the argument components:
 *
 *   namespace Vector
 *   def sum (v : Vector α n) : α            -- ClassType = Vector
 *
 * For the function-view namespace `Function` every function type counts, and a
 * function type is named `Function` + the class of its domain (`Fin` ⇒
 * `FunctionFin`, `α` ⇒ `Function`, `α → β → γ` ⇒ `Function_Function`).
 * `Function` is binary: when the codomain has the same class as the domain both
 * are kept and the name ends in `S` (`Fin n → Fin n` ⇒ `FunctionFinS`).
 *
 * When no explicit argument has such a type there is no ClassType: the
 * declaration is a static method of its namespace and the path starts with the
 * namespace instead:
 *
 *   <Root>/<Namespace>/<ReturnType>/<Arg0Type>/…
 *
 * Usage:
 *   node scripts/defPath.js [--json|--table] [--def <name>] [--move] <file.lean>
 *
 * The default output is one `√` / `×` line per declaration; `--table` renders a
 * markdown table. A `×` means the file is not at the path the rule prescribes.
 *
 * With `--def <name> --move`, the declaration is relocated to its prescribed
 * path (the file is created with `module` + the source's imports +
 * `@[expose] public section` when missing) and verified with
 * `lake build <source> <target>`. Add `--build-all` to build the whole repo,
 * `--no-build` to skip the final build, or `--dry-run` to print the plan without
 * writing. Moves involving opens compare elaborated declarations in temporary
 * files before writing. The move implementation lives in `scripts/defMove.js`
 * and is loaded only for `--move`.
 */
import fs from "fs";
import path from "path";
import { pathToFileURL } from "url";
import { compile } from "../server/parser/lean.js";
import { REPO_ROOT } from "../server/lean/modulePath.js";
import { cls, unwrapParen } from "../server/lemmaSection.js";
import { json2dag, dag2suggession, json2pathPatterns } from "../server/parser/lean/json2regex.js";

/** The parser does not handle `@[expose] … section` / attributes on `meta def`; they
 *  carry no information for the signature, so drop every attribute bracket. */
export function stripAttributes(source) {
  return String(source || "").replace(/@\[[^\]]*\]/g, "").replace(/\r\n/g, "\n");
}

function isGroup(n) {
  const c = cls(n);
  return c === "LeanArgsSpaceSeparated" || c === "LeanArgsNewLineSeparated" || c === "LeanArgsIndented";
}

function firstMeaningful(nodes) {
  return (nodes || []).find((n) => n && cls(n) !== "LeanLineComment") || null;
}

function nameText(node) {
  if (!node) return "";
  if (cls(node) === "LeanToken") return node.text || "";
  if (cls(node) === "LeanProperty" || cls(node) === "LeanGet")
    return (node.args || []).map(nameText).filter(Boolean).join(".");
  const text = String(node).trim();
  return text.split(/\s+/)[0] || "";
}

function ungroup(node) {
  let n = unwrapParen(node);
  for (;;) {
    const c = cls(n);
    // An equation-compiler arm is parsed as `type | pattern => rhs`; only the type matters.
    if (c === "LeanCond") {
      n = unwrapParen(firstMeaningful(n.args));
      continue;
    }
    if (c === "LeanStatements" || isGroup(n)) {
      const children = (n.args || []).filter((a) => cls(a) !== "LeanLineComment");
      if (children.length === 1) {
        n = unwrapParen(children[0]);
        continue;
      }
    }
    break;
  }
  return n;
}

/** Lowercase identifier (Latin or Greek) that names a type variable. */
function isTypeVariable(text) {
  if (!text) return false;
  return /^[\p{Ll}]/u.test(text) && !/^l\d+[A-Z]/.test(text);
}

function isArrow(node) {
  return cls(ungroup(node)) === "Lean_rightarrow";
}

/** Unicode type heads must never reach a path component: they normalize to the
 *  ASCII class name. `ℂ` and `ℝ*` are listed too because the parser hands them
 *  to `tokenClassName` as bare tokens (`(s : ℂ)`, `(x : ℝ*)`). */
const UNICODE_TYPE_ALIASES = {
  "ℕ": "Nat",
  "ℤ": "Int",
  "ℝ": "Real",
  "ℚ": "Rat",
  "ℂ": "Complex",
  "ℝ*": "Hyperreal",
};

function tokenClassName(text) {
  if (!text) return "";
  if (text === "Prop") return "Prop";
  if (/^(Type|Sort)\*?$/.test(text)) return "Type";
  if (isTypeVariable(text)) return "Type";
  return UNICODE_TYPE_ALIASES[text] ?? text;
}

/** `ℝ*` also appears embedded in a compound fingerprint token (`Functionℝ*`),
 *  which the bare-token map above cannot match, so rewrite it there as well. */
function normalizeFingerprintToken(token) {
  return String(token).replace(/ℝ\*/g, "Hyperreal");
}

/**
 * Fingerprint token of a node: the parser's own `toJSON` ⇒ DAG ⇒ suggestion
 * pipeline. `×` ⇒ `Times…`, `=` ⇒ `Eq`, `Fin n → Fin n` ⇒ `FunctionFinS`.
 */
function fingerprintToken(node) {
  if (typeof node.toJSON !== "function") return "";
  const json = node.toJSON();
  try {
    const token = json2pathPatterns(json)[0]?.token;
    if (token) return normalizeFingerprintToken(token);
  } catch {
    // A degenerate curried arrow yields an invalid validation regex (`(_|*_)`);
    // fall back to the raw suggestion, which is still the fingerprint token.
  }
  return normalizeFingerprintToken(dag2suggession(json2dag(json)));
}

/**
 * Structural class token of a type, determined by the node's own fingerprint
 * (`toJSON` ⇒ DAG ⇒ suggestion): `×` ⇒ `TimesList_Expr`, `=` ⇒ `Eq`,
 * `Fin n → Fin n` ⇒ `FunctionFinS`, `Vector α n` ⇒ `Vector`. Type variables are
 * elided.
 */
function structToken(node) {
  const n = ungroup(node);
  if (!n) return "";
  const kind = cls(n);
  if (kind === "LeanToken") return isTypeVariable(n.text) ? "" : tokenClassName(n.text);
  // Dotted name: the last segment is the head (`Lean.Expr` ⇒ `Expr`).
  if (kind === "LeanProperty" || kind === "LeanGet") {
    const args = (n.args || []).filter((a) => cls(a) !== "LeanLineComment");
    return structToken(args[args.length - 1]);
  }
  // Argument lists (space-, newline-, comma-separated, …) concatenate their parts.
  if (kind === "LeanStatements" || kind.startsWith("LeanArgs")) {
    return (n.args || [])
      .filter((a) => a && cls(a) !== "LeanLineComment")
      .map(structToken)
      .join("");
  }
  // Arrows, operators, products, … are all named by the fingerprint.
  return fingerprintToken(n);
}

/**
 * Class token used as a path component for a type expression.
 * `Fin n → α` ⇒ `FunctionFin`, `Fin (m * n) → α` ⇒ `FunctionFinMul`, `α → β` ⇒
 * `Function`, `α → β → γ` ⇒ `Function_Function`, `List α` ⇒ `List`,
 * `n = n'` ⇒ `Eq`; a bare type variable ⇒ `Type`, `ℕ` ⇒ `Nat`.
 */
export function classNameOfType(node) {
  if (!node) return "";
  const token = structToken(node);
  return token === "" ? "Type" : token;
}

/**
 * Leading constructor token of a type, used to test namespace membership:
 * `List EventuallyLayer` ⇒ `List`, `Lean.Expr` ⇒ `Expr`, `Fin n` ⇒ `Fin`.
 * (`structToken` would concatenate an applied type to `ListEventuallyLayer`.)
 */
function headClassOf(node) {
  const n = ungroup(node);
  if (!n) return "";
  const kind = cls(n);
  if (kind === "LeanToken") return isTypeVariable(n.text) ? "" : tokenClassName(n.text);
  if (kind === "LeanProperty" || kind === "LeanGet") {
    const args = (n.args || []).filter((a) => cls(a) !== "LeanLineComment");
    return headClassOf(args[args.length - 1]);
  }
  if (kind === "LeanStatements" || kind.startsWith("LeanArgs")) {
    return headClassOf(firstMeaningful(n.args));
  }
  // The arrow type constructor is `Function`, so an arrow-typed binder
  // (`v : Fin n → α`) belongs to `namespace Function`.
  if (kind === "Lean_rightarrow") return "Function";
  return "";
}

function binderNameCount(node) {
  const kind = cls(node);
  if (kind === "LeanLineComment" || kind === "LeanBlockComment" || kind === "LeanCaret") return 0;
  if (isGroup(node) || kind === "LeanStatements") {
    return (node.args || []).reduce((count, name) => count + binderNameCount(name), 0);
  }
  return node ? 1 : 0;
}

function bindersOf(node) {
  const c = cls(node);
  if (c !== "LeanParenthesis" && c !== "LeanBrace" && c !== "LeanBracket") return null;
  const inner = ungroup(firstMeaningful(node.args));
  const annotation = cls(inner) === "LeanAssign" ? inner.args[0] : inner;
  if (cls(annotation) !== "LeanColon") return null;
  const [names, typeNode] = annotation.args || [];
  const kind = c === "LeanParenthesis" ? "explicit" : "other";
  // An instance binder introduces one parameter, even if its name is omitted.
  const count = c === "LeanBracket" ? 1 : binderNameCount(names);
  return Array.from({ length: count }, () => ({ kind, typeNode }));
}

function collectBinders(node, out) {
  if (!node) return out;
  const binders = bindersOf(node);
  if (binders) {
    out.push(...binders);
    return out;
  }
  if (isGroup(node) || cls(node) === "LeanStatements") {
    for (const child of node.args || []) collectBinders(child, out);
  }
  return out;
}

/** Deepest `LeanColon` of a declaration header (equation-compiler `def`s put it
 *  under a `LeanRightarrow` instead of a `LeanAssign`). */
function findColon(node) {
  if (!node || typeof node !== "object") return null;
  if (cls(node) === "LeanColon") return node;
  for (const child of node.args || []) {
    const found = findColon(child);
    if (found) return found;
  }
  return null;
}

/** Name, explicit binders and return type of a `def` node. */
export function defSignature(defNode) {
  const assignment = (defNode.args || []).find(
    (a) => cls(a) === "LeanAssign" || cls(a) === "LeanRightarrow" || cls(a) === "LeanDeclarationEquations",
  );
  const colon = assignment?.args?.find((a) => cls(a) === "LeanColon") || findColon(assignment);
  if (!colon) return null;
  const [head, ...rest] = colon.args || [];
  let nameNode;
  let binderContainer = null;
  if (isGroup(head)) {
    nameNode = firstMeaningful(head.args);
    binderContainer = head;
  } else {
    nameNode = head;
  }
  const meaningfulRest = (rest || []).filter((a) => cls(a) !== "LeanLineComment");
  let returnNode = meaningfulRest[meaningfulRest.length - 1];
  const binders = [];
  if (binderContainer) {
    const children = (binderContainer.args || []).filter((a) => cls(a) !== "LeanLineComment");
    for (const child of children.slice(1)) collectBinders(child, binders);
    for (const child of meaningfulRest.slice(0, -1)) collectBinders(child, binders);
  } else {
    for (const child of meaningfulRest.slice(0, -1)) collectBinders(child, binders);
  }
  // Equation-style `def` (`| … => …`): the signature is written as a bare arrow
  // type, so `A → B` means the same as `(x : A) : B`. Peel the leading arrows
  // into explicit arguments so this form classifies like its binder equivalent.
  if (cls(assignment) === "LeanDeclarationEquations") {
    while (isArrow(returnNode)) {
      const [domain, codomain] = ungroup(returnNode).args || [];
      binders.push({ kind: "explicit", typeNode: domain });
      returnNode = codomain;
    }
  }
  return {
    name: nameText(nameNode),
    binders,
    explicit: binders.filter((b) => b.kind === "explicit"),
    returnNode,
  };
}

export function namespaceName(node) {
  const text = String(node || "").replace(/^namespace\s+/, "").replace(/\s+$/, "").trim();
  return text;
}

function namespacesMatch(qualifier, classToken) {
  return Boolean(qualifier) && classToken === qualifier;
}

function componentsFor(qualifier, signature) {
  const { explicit, returnNode } = signature;
  if (!returnNode) return null;
  const returnClass = classNameOfType(returnNode);
  const argClass = (binder) => classNameOfType(binder.typeNode);
  const argHead = (binder) => headClassOf(binder.typeNode);
  const classAt = explicit.findIndex((binder) => namespacesMatch(qualifier, argHead(binder)));
  // De Bruijn order: index 0 is the last explicit argument, so reversing the
  // source order lists Arg0Type, Arg1Type, ….
  const argClasses = (binders) => binders.map(argClass).reverse();
  if (classAt < 0) {
    const parts = [qualifier, returnClass, ...argClasses(explicit)].filter(Boolean);
    return { components: parts, classType: null };
  }
  const classType = argClass(explicit[classAt]);
  // Every other explicit argument is an extra argument, including ones written
  // before the ClassType (`Function.cons (a : α) … (v : Fin n → α)` ⇒ `/Type`).
  const extras = explicit.filter((_, index) => index !== classAt);
  const parts = [classType, returnClass, ...argClasses(extras)].filter(Boolean);
  return { components: parts, classType };
}

const DECLARATION_ROOTS = {
  Lean_def: "Def",
  Lean_lemma: "Theorem",
  Lean_theorem: "Theorem",
};

/**
 * `Def/FunctionFin/FunctionFin/Function.lean` for a `Function.map` definition;
 * lemma and theorem signatures use the same components under `Theorem/`.
 */
export function suggestedDefPath(qualifier, signature, kind = "Lean_def") {
  const result = componentsFor(qualifier, signature);
  if (!result || !result.components.length) return null;
  const root = DECLARATION_ROOTS[kind] || "Def";
  return { ...result, path: [root, ...result.components].join("/") + ".lean" };
}

const DECLARATION_KINDS = new Set(Object.keys(DECLARATION_ROOTS));

/** `def`, `lemma`, and `theorem` all have a name/binder/type/value signature. */
export function isDefLike(node) {
  return DECLARATION_KINDS.has(cls(node));
}

function walkModule(ast, visit) {
  const stack = [];
  for (const node of ast.args || []) {
    const c = cls(node);
    if (c === "Lean_namespace") {
      stack.push(namespaceName(node));
    } else if (c === "Lean_section") {
      stack.push("");
    } else if (c === "Lean_end") {
      stack.pop();
    } else {
      const declaration = unwrappedCommand(node);
      if (isDefLike(declaration)) visit(declaration, stack.filter(Boolean));
    }
  }
}

export function unwrappedCommand(node) {
  while (node.localCommand) node = node.localCommand;
  return node;
}

/**
 * Every `def`, `lemma`, or `theorem` of a Lean file with its prescribed and actual path.
 *
 * @param {string} filePath
 * @param {{ source?: string, def?: string, root?: string }} [options]
 * @returns {{ defs: object[], ok: boolean }}
 */
export function defPaths(filePath, options = {}) {
  const abs = path.resolve(filePath);
  const source = options.source != null
    ? String(options.source)
    : fs.readFileSync(abs, "utf8");
  const ast = compile(stripAttributes(source));
  const actual = path.relative(options.root || REPO_ROOT, abs).replace(/\\/g, "/");
  const defs = [];
  walkModule(ast, (node, enclosing) => {
    const signature = defSignature(node);
    if (!signature || !signature.name) return;
    const fullName = [...enclosing, signature.name].filter(Boolean).join(".");
    if (options.def && options.def !== fullName && options.def !== signature.name) return;
    const namespace = fullName.split(".").slice(0, -1).join(".");
    const qualifier = namespace.split(".").pop() || "";
    const suggestion = suggestedDefPath(qualifier, signature, cls(node));
    const expected = suggestion?.path ?? null;
    defs.push({
      name: fullName,
      line: node.line,
      namespace,
      classType: suggestion?.classType ?? null,
      returnType: signature.returnNode ? classNameOfType(signature.returnNode) : null,
      expected,
      actual,
      ok: !!expected && expected === actual,
    });
  });
  return { defs, ok: defs.every((def) => def.ok) };
}

/** Prescribed path for one declaration (by full or short name). */
export function defPath(filePath, defName, options = {}) {
  const { defs } = defPaths(filePath, { ...options, def: defName });
  if (!defs.length) throw new Error(`No def named ${defName} in ${filePath}`);
  return defs[0];
}

function renderTable(defs) {
  const cell = (value) => String(value ?? "—").replace(/\|/g, "\\|").replace(/[\r\n]+/g, " ");
  return [
    "| def | expected | actual | verdict |",
    "| --- | --- | --- | --- |",
    ...defs.map((def) =>
      `| ${cell(def.name)} | ${cell(def.expected)} | ${cell(def.actual)} | ${def.ok ? "√" : "×"} |`),
  ].join("\n");
}

function renderLines(defs) {
  return defs.map((def) => {
    if (def.ok) return `√ ${def.name} -> ${def.expected}`;
    const expected = def.expected ?? "(could not classify)";
    return `× ${def.name} -> ${expected}  (actual: ${def.actual})`;
  }).join("\n");
}

function renderMove(report) {
  if (!report.moved) return `move skipped: ${report.reason}`;
  const out = [
    `${report.dryRun ? "[dry-run] " : ""}moved ${report.info.name}`,
    `  from: ${report.from}`,
    `  to:   ${report.to}${report.created ? "  (created)" : ""}`,
    report.build
      ? `  build: ${report.build.ok ? "ok" : "FAILED (" + report.build.status + ")"}`
      : "  build: skipped",
  ];
  if (report.retired) {
    out.push(`  ${report.dryRun ? "would retire" : "retired"} import-only source`);
    for (const caller of report.callers) out.push(`  ${report.dryRun ? "would expand" : "expanded"} imports in ${caller}`);
  }
  for (const p of report.prune || []) {
    out.push(`  imports[${p.file}]: ${p.ok ? "pruned" : "prune FAILED (" + p.status + ")"}`);
  }
  return out.join("\n");
}

async function cli() {
  const options = new Map();
  let file;
  const argv = process.argv.slice(2);
  try {
    for (let i = 0; i < argv.length; i++) {
      const arg = argv[i];
      if (
        arg === "--json" ||
        arg === "--table" ||
        arg === "--move" ||
        arg === "--dry-run" ||
        arg === "--no-build" ||
        arg === "--build-all"
      ) {
        options.set(arg, true);
      } else if (arg === "--def") {
        const value = argv[++i];
        if (!value || value.startsWith("-")) throw new Error("--def requires a value");
        options.set("--def", value);
      } else if (arg.startsWith("-") || file) throw new Error(`Unexpected argument: ${arg}`);
      else file = arg;
    }
    if (!file) {
      throw new Error(
        "Usage: node scripts/defPath.js [--json|--table] [--def <name>] [--move [--dry-run|--no-build|--build-all]] <file.lean>",
      );
    }
    const { defs, ok } = defPaths(file, { def: options.get("--def") });
    if (options.has("--json")) console.log(JSON.stringify({ defs, ok }, null, 2));
    else if (options.has("--table")) console.log(renderTable(defs));
    else console.log(renderLines(defs));
    if (!ok) process.exitCode = 1;

    if (options.has("--move")) {
      const { moveDef } = await import("./defMove.js");
      const defName = options.get("--def");
      if (!defName) throw new Error("--move requires --def <name>");
      if (defs.length !== 1) throw new Error("--move: --def must match exactly one declaration");
      const report = moveDef(file, defName, {
        dryRun: options.has("--dry-run"),
        build: !options.has("--no-build"),
        buildAll: options.has("--build-all"),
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
