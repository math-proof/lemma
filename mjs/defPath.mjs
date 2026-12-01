/**
 * Canonical module path of a `def`, and a placement lint for the `Def/` tree.
 *
 * The path scheme is
 *
 *   Def/ClassType/ReturnType/Arg0Type/Arg1Type/….lean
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
 *   Def/<Namespace>/<ReturnType>/<Arg0Type>/…
 *
 * Usage:
 *   node mjs/defPath.mjs [--json|--table] [--def <name>] [--move] <file.lean>
 *
 * The default output is one `√` / `×` line per declaration; `--table` renders a
 * markdown table. A `×` means the file is not at the path the rule prescribes.
 *
 * With `--def <name> --move`, the declaration is relocated to its prescribed
 * path (the file is created with `module` + the source's imports +
 * `@[expose] public section` when missing) and verified with
 * `lake build <source> <target>`. Add `--build-all` to build the whole repo,
 * `--no-build` to skip the build, or `--dry-run` to print the plan without
 * writing.
 */
import fs from "fs";
import path from "path";
import { pathToFileURL } from "url";
import { spawnSync } from "node:child_process";
import { compile } from "../js/parser/lean.js";
import { REPO_ROOT, fileExists, leanFilePathToModule } from "./lean/modulePath.mjs";
import { TYPE_TO_SECTION, cls, unwrapParen } from "./lemmaSection.mjs";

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

/** Lowercase identifier (Latin or Greek) that is not a known type constructor. */
function isTypeVariable(text) {
  if (!text || TYPE_TO_SECTION[text]) return false;
  return /^[\p{Ll}]/u.test(text) && !/^l\d+[A-Z]/.test(text);
}

function isArrow(node) {
  return cls(ungroup(node)) === "Lean_rightarrow";
}

function tokenClassName(text) {
  if (!text) return "";
  if (text === "Prop") return "Prop";
  if (/^(Type|Sort)\*?$/.test(text)) return "Type";
  if (TYPE_TO_SECTION[text]) return TYPE_TO_SECTION[text];
  if (isTypeVariable(text)) return "Type";
  return text;
}

/** Binary/unary arithmetic constructors → the token the fingerprint namer uses. */
const ARITH_CLASS = {
  LeanMul: "Mul",
  LeanAdd: "Add",
  LeanSub: "Sub",
  LeanDiv: "Div",
  LeanPow: "Pow",
  LeanNeg: "Neg",
  LeanDvd: "Dvd",
};

/**
 * Fingerprint token for an arithmetic node, matching the namer: operator plus
 * operand tokens where a type variable is `_` and a trailing `_` run is trimmed.
 * `m * n` ⇒ `Mul`, `m + n` ⇒ `Add`, `n + 1` ⇒ `Add_1`, `2 * n` ⇒ `Mul2`,
 * `m * n + m` ⇒ `AddMul`.
 */
function arithToken(node) {
  const op = ARITH_CLASS[cls(node)];
  const parts = (node.args || [])
    .filter((a) => a && cls(a) !== "LeanLineComment")
    .map(arithOperand)
    .join("");
  return (op + parts).replace(/_+$/, "");
}

function arithOperand(node) {
  const n = ungroup(node);
  if (!n) return "_";
  if (cls(n) === "LeanToken") return isTypeVariable(n.text) ? "_" : tokenClassName(n.text);
  if (ARITH_CLASS[cls(n)]) return arithToken(n);
  if (cls(n) === "LeanEq") return "Eq";
  if (isGroup(n) || cls(n) === "LeanStatements") {
    return (n.args || [])
      .filter((a) => a && cls(a) !== "LeanLineComment")
      .map(arithOperand)
      .join("");
  }
  return structToken(n);
}

/**
 * Structural class token of a type: constructor heads are concatenated and type
 * variables are elided, mirroring the fingerprint spelling. `Fin (m * n) → α`
 * is `Function(Fin(Mul__))_` ⇒ `FunctionFinMul`; `Vector α n` ⇒ `Vector`; `n = n'` ⇒ `Eq`.
 */
function structToken(node) {
  const n = ungroup(node);
  if (!n) return "";
  if (isArrow(n)) return functionClassName(n);
  if (cls(n) === "LeanToken") return isTypeVariable(n.text) ? "" : tokenClassName(n.text);
  // `a = b` is `Eq a b`; the head constructor is `Eq`, not the first token `a`.
  if (cls(n) === "LeanEq") return "Eq";
  if (ARITH_CLASS[cls(n)]) return arithToken(n);
  if (isGroup(n) || cls(n) === "LeanStatements") {
    return (n.args || [])
      .filter((a) => a && cls(a) !== "LeanLineComment")
      .map(structToken)
      .join("");
  }
  if (cls(n) === "LeanProperty" || cls(n) === "LeanGet") {
    const args = (n.args || []).filter((a) => cls(a) !== "LeanLineComment");
    return structToken(args[args.length - 1]);
  }
  // Fallback: only a clean leading identifier is usable; anything else (a
  // lambda, an unhandled operator such as `++`) is elided so it cannot inject
  // syntax like `(`, `,` or `/` into the path.
  const head = (String(n).trim().match(/^[\p{L}\p{N}_][\p{L}\p{N}_']*/u) || [""])[0];
  return head && !isTypeVariable(head) ? tokenClassName(head) : "";
}

/** Class of the domain of an arrow: `Fin (m * n)` ⇒ `FinMul`, a type variable ⇒ ``. */
function domainSuffix(node) {
  return structToken(node);
}

function functionClassName(node) {
  const arrow = ungroup(node);
  const [domain, codomain] = arrow.args || [];
  const suffix = domainSuffix(domain);
  if (isArrow(codomain)) return `Function${suffix}_${functionClassName(codomain)}`;
  // Binary `Function`: `Fin n → Fin n` keeps both arguments and is spelled `FunctionFinS`.
  if (suffix && classNameOfType(codomain) === suffix) return `Function${suffix}S`;
  return `Function${suffix}`;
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

function binderOf(node) {
  const c = cls(node);
  if (c !== "LeanParenthesis" && c !== "LeanBrace" && c !== "LeanBracket") return null;
  const inner = ungroup(firstMeaningful(node.args));
  if (!inner || cls(inner) !== "LeanColon") return null;
  const [, typeNode] = inner.args || [];
  return { kind: c === "LeanParenthesis" ? "explicit" : "other", typeNode };
}

function collectBinders(node, out) {
  if (!node) return out;
  const binder = binderOf(node);
  if (binder) {
    out.push(binder);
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
    (a) => cls(a) === "LeanAssign" || cls(a) === "LeanRightarrow",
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
  const returnNode = meaningfulRest[meaningfulRest.length - 1];
  const binders = [];
  if (binderContainer) {
    const children = (binderContainer.args || []).filter((a) => cls(a) !== "LeanLineComment");
    for (const child of children.slice(1)) collectBinders(child, binders);
    for (const child of meaningfulRest.slice(0, -1)) collectBinders(child, binders);
  } else {
    for (const child of meaningfulRest.slice(0, -1)) collectBinders(child, binders);
  }
  return {
    name: nameText(nameNode),
    binders,
    explicit: binders.filter((b) => b.kind === "explicit"),
    returnNode,
  };
}

function namespaceName(node) {
  const text = String(node || "").replace(/^namespace\s+/, "").replace(/\s+$/, "").trim();
  return text;
}

function namespacesMatch(qualifier, classToken) {
  if (!qualifier || !classToken) return false;
  if (qualifier === "Function") return classToken === "Function" || classToken.startsWith("Function_") || /^Function[A-Z]/.test(classToken);
  return classToken === qualifier || classToken === TYPE_TO_SECTION[qualifier];
}

function componentsFor(qualifier, signature) {
  const { explicit, returnNode } = signature;
  if (!returnNode) return null;
  const returnClass = classNameOfType(returnNode);
  const argClass = (binder) => classNameOfType(binder.typeNode);
  const classAt = explicit.findIndex((binder) => namespacesMatch(qualifier, argClass(binder)));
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

/** `Def/FunctionFin/FunctionFin/Function.lean` for `Function.map (v : Fin n → α) (f : α → β) : Fin n → β`. */
export function suggestedDefPath(qualifier, signature) {
  const result = componentsFor(qualifier, signature);
  if (!result || !result.components.length) return null;
  return { ...result, path: ["Def", ...result.components].join("/") + ".lean" };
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
    } else if (c === "Lean_def") {
      visit(node, stack.filter(Boolean));
    }
  }
}

/**
 * Every `def` of a Lean file with its prescribed and actual path.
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
    const suggestion = suggestedDefPath(qualifier, signature);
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

// ---------------------------------------------------------------------------
// --move: relocate a def to its canonical prescribed path.
// ---------------------------------------------------------------------------

/** The blank-line placeholder node the parser emits for an empty line. */
function isCaret(n) {
  return cls(n) === "LeanCaret";
}

/** Top-level statement children of the parsed module, in source order. */
function topChildren(ast) {
  return ast?.args || [];
}

/** 1-indexed line of the docstring sitting directly above a top-level def.
 *  Blank lines left by stripped `@[...]` attributes are skipped. Null when none. */
function precedingDocLine(children, defIndex) {
  let j = defIndex - 1;
  while (j >= 0 && isCaret(children[j])) j--;
  if (j >= 0 && cls(children[j]) === "LeanDocString") return children[j].line;
  return null;
}

/** 1-indexed line of the next non-blank top-level sibling, or null at EOF. */
function nextSiblingLine(children, defIndex) {
  for (let i = defIndex + 1; i < children.length; i++) {
    if (!isCaret(children[i])) return children[i].line;
  }
  return null;
}

/** Source block of a top-level def (docstring + attributes + declaration) and the
 *  0-indexed [start, end) line range to delete from the source file. */
function extractDefBlock(source, defLine, docLine, nextLine) {
  const lines = source.split("\n");
  let startIdx = (docLine ?? defLine) - 1;
  // Pull in any `@[attribute]` lines immediately above the docstring/def.
  let k = startIdx - 1;
  while (k >= 0 && /^\s*@\[/.test(lines[k])) {
    startIdx = k;
    k--;
  }
  const endIdx = nextLine != null ? nextLine - 1 : lines.length;
  return { startIdx, endIdx, block: lines.slice(startIdx, endIdx).join("\n") };
}

/** Collapse a run of 2+ blank lines at a 0-indexed seam down to a single one. */
function collapseBlankRun(lines, seam) {
  let i = seam;
  while (i > 0 && lines[i - 1] === "") i--;
  let j = seam;
  while (j < lines.length && lines[j] === "") j++;
  if (j - i > 1) lines.splice(i, j - i - 1);
  return lines;
}

/**
 * Move one `def` to the path `defPath` prescribes for it.
 *
 * - Extracts the docstring + declaration from `filePath` using the parsed AST
 *   for exact boundaries.
 * - Appends it to the target file (creating it with `module` + the source's
 *   imports + `@[expose] public section` when absent).
 * - By default verifies with `lake build <source> <target>`; pass
 *   `build: false` to skip. `dryRun: true` reports the plan without writing.
 *
 * @param {string} filePath
 * @param {string} defName
 * @param {{ dryRun?: boolean, build?: boolean, buildAll?: boolean }} [options]
 */
export function moveDef(filePath, defName, options = {}) {
  const abs = path.resolve(filePath);
  const source = fs.readFileSync(abs, "utf8");
  const info = defPath(abs, defName);
  if (info.ok) return { moved: false, reason: "already at canonical path", info };
  if (!info.expected) return { moved: false, reason: "could not classify a canonical path", info };

  const targetAbs = path.join(REPO_ROOT, info.expected);
  if (path.resolve(targetAbs) === path.resolve(abs)) {
    return { moved: false, reason: "target equals source", info };
  }

  const ast = compile(stripAttributes(source));
  const children = topChildren(ast);
  const defIndex = children.findIndex((c) => cls(c) === "Lean_def" && c.line === info.line);
  if (defIndex < 0) {
    return { moved: false, reason: `def ${defName} not found at line ${info.line}`, info };
  }
  const docLine = precedingDocLine(children, defIndex);
  const nextLine = nextSiblingLine(children, defIndex);
  const { startIdx, endIdx, block } = extractDefBlock(source, info.line, docLine, nextLine);
  const trimmedBlock = block.replace(/\s+$/, "");

  const lines = source.split("\n");
  const newSourceLines = collapseBlankRun(
    [...lines.slice(0, startIdx), ...lines.slice(endIdx)],
    startIdx,
  );
  const newSource = newSourceLines.join("\n");

  let targetSource;
  let created = false;
  if (fileExists(targetAbs)) {
    targetSource = fs.readFileSync(targetAbs, "utf8");
  } else {
    created = true;
    const imports = source
      .split("\n")
      .filter((l) => /^\s*(public\s+)?import\s+/.test(l))
      .join("\n");
    targetSource = ["module", "", imports, "", "@[expose] public section", "", ""].join("\n");
  }
  let tgt = targetSource.replace(/\s+$/, "");
  tgt += (tgt.endsWith("\n") ? "" : "\n") + "\n" + trimmedBlock + "\n";

  if (!options.dryRun) {
    fs.mkdirSync(path.dirname(targetAbs), { recursive: true });
    fs.writeFileSync(abs, newSource, "utf8");
    fs.writeFileSync(targetAbs, tgt, "utf8");
  }

  const srcModule = leanFilePathToModule(abs) ?? info.actual.replace(/\.lean$/, "").replace(/\//g, ".");
  const tgtModule = info.expected.replace(/\.lean$/, "").replace(/\//g, ".");
  let buildResult = null;
  if (!options.dryRun && options.build !== false) {
    const args = options.buildAll ? ["build"] : ["build", srcModule, tgtModule];
    const r = spawnSync("lake", args, {
      cwd: REPO_ROOT,
      encoding: "utf8",
      maxBuffer: 200 * 1024 * 1024,
    });
    buildResult = {
      ok: r.status === 0,
      status: r.status,
      output: [r.stdout, r.stderr].filter(Boolean).join("\n"),
    };
  }

  return {
    moved: true,
    created,
    dryRun: !!options.dryRun,
    info,
    from: path.relative(REPO_ROOT, abs),
    to: info.expected,
    block: trimmedBlock,
    build: buildResult,
  };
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
        "Usage: node mjs/defPath.mjs [--json|--table] [--def <name>] [--move [--dry-run|--no-build|--build-all]] <file.lean>",
      );
    }
    const { defs, ok } = defPaths(file, { def: options.get("--def") });
    if (options.has("--json")) console.log(JSON.stringify({ defs, ok }, null, 2));
    else if (options.has("--table")) console.log(renderTable(defs));
    else console.log(renderLines(defs));
    if (!ok) process.exitCode = 1;

    if (options.has("--move")) {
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
