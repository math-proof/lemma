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
 *   node scripts/defPath.mjs [--json|--table] [--def <name>] [--move] <file.lean>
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
 * files before writing.
 */
import fs from "fs";
import path from "path";
import { pathToFileURL } from "url";
import { spawnSync } from "node:child_process";
import { compile } from "../server/parser/lean.mjs";
import { importEntries, minimizeImports } from "./prune_import.mjs";
import { REPO_ROOT, fileExists, leanFilePathToModule } from "../server/lean/modulePath.mjs";
import { cls, unwrapParen } from "../server/lemmaSection.mjs";
import { json2dag, dag2suggession, json2pathPatterns } from "../server/parser/lean/json2regex.mjs";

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

function namespaceName(node) {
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
    } else {
      const declaration = unwrappedCommand(node);
      if (cls(declaration) === "Lean_def") visit(declaration, stack.filter(Boolean));
    }
  }
}

function unwrappedCommand(node) {
  while (node.localCommand) node = node.localCommand;
  return node;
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

function moveContext(children, defIndex) {
  const scopes = [{ opens: [] }];
  for (const node of children.slice(0, defIndex)) {
    switch (cls(node)) {
      case "Lean_namespace":
        scopes.push({ namespace: namespaceName(node), opens: [] });
        break;
      case "Lean_section":
        scopes.push({ opens: [] });
        break;
      case "Lean_end":
        if (scopes.length > 1) scopes.pop();
        break;
      case "Lean_open":
        if (!node.local) scopes.at(-1).opens.push(String(node));
        break;
    }
  }
  return {
    opens: scopes.flatMap(scope => scope.opens),
    namespace: scopes.map(scope => scope.namespace).filter(Boolean).join("."),
  };
}

/** Yield single-directive removals. Use AST command boundaries and leave
 * directives with unrecognized source formatting in place. */
function* withoutOneOpen(source) {
  const lines = source.split("\n");
  for (let node of topChildren(compile(stripAttributes(source)))) {
    let offset = 0;
    while (cls(node) === "Lean_open") {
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

// Elaborated declarations carry three module/position-dependent artifacts that
// are invisible to behavior: hygienic macro-scope names, `panic!`'s baked-in
// module name, and `panic!`'s source line/column. Erase or normalize each so
// the same declaration fingerprints identically in the source and target files.
const openProbe = `
partial def eraseScopes : Lean.Expr → Lean.Expr
  | .lam n t b bi => .lam n.eraseMacroScopes (eraseScopes t) (eraseScopes b) bi
  | .forallE n t b bi => .forallE n.eraseMacroScopes (eraseScopes t) (eraseScopes b) bi
  | .letE n t v b nd => .letE n.eraseMacroScopes (eraseScopes t) (eraseScopes v) (eraseScopes b) nd
  | e@(.app _ _) =>
    let head := eraseScopes (Lean.Expr.getAppFn e)
    let args := Lean.Expr.getAppArgs e |>.map eraseScopes
    let args :=
      if head.isConstOf \`panicWithPosWithDecl && args.size == 7 then
        args.set! 2 (.lit (.strVal "")) |>.set! 4 (.lit (.natVal 0)) |>.set! 5 (.lit (.natVal 0))
      else if head.isConstOf \`panicWithPos && args.size == 6 then
        args.set! 2 (.lit (.strVal "")) |>.set! 3 (.lit (.natVal 0)) |>.set! 4 (.lit (.natVal 0))
      else args
    Lean.mkAppN head args
  | .const n us =>
    -- Equation-compiler match auxiliaries are shared between declarations and
    -- their owning prefix and counter change as declarations move; keep only
    -- the stable "match_N" shape.
    let n := match n.componentsRev with
      | c :: _ => if c.toString.startsWith "match_" then Lean.Name.str Lean.Name.anonymous "match_N" else n
      | [] => n
    .const n us
  | .mdata d b => .mdata d (eraseScopes b)
  | .proj s i b => .proj s i (eraseScopes b)
  | e => e

run_cmd do
  let env ← Lean.getEnv
  for (name, info) in env.constants.map₂.toList do
    let exprs := reprStr (eraseScopes info.type, info.value?.map eraseScopes)
    IO.println ("DEF_PATH_OPEN " ++ reprStr name.toString ++ " " ++ reprStr exprs)
`;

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
function linkProbeArtifacts(build, artifacts, replaced) {
  if (!fs.existsSync(build)) return;
  fs.mkdirSync(artifacts, { recursive: true });
  for (const entry of fs.readdirSync(build, { withFileTypes: true })) {
    const input = path.join(build, entry.name);
    const output = path.join(artifacts, entry.name);
    const descendants = replaced.filter(file => file.startsWith(entry.name + path.sep));
    if (descendants.length) {
      linkProbeArtifacts(input, output, descendants.map(file => file.slice(entry.name.length + 1)));
    } else if (!replaced.some(file => entry.name === file || entry.name.startsWith(file + "."))) {
      fs.symlinkSync(input, output, entry.isDirectory() ? "dir" : "file");
    }
  }
}

function verifyMove(original, source, target, sourceRel, targetRel, name, existingTarget, targetModule) {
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
      "env", "bash", "-c", 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean "$@"',
      "defPath", artifacts, `--root=${dir}`, ...args, probe,
    ], { cwd: REPO_ROOT, encoding: "utf8", maxBuffer: 200 * 1024 * 1024 });
  };
  // Normalize the module-name literal that `panic!` bakes into the elaborated
  // value, then flatten the pretty-printed repr: its line breaks depend on the
  // string widths, so source and target otherwise differ only by layout.
  const normalizeFingerprintRow = (row, file) =>
    row.replaceAll(file.replace(/\.lean$/, "").split(/[\\/]/).join("."), "<module>")
      .replace(/\\n[ \t]*/g, " ")
      .replace(/\s+/g, " ");
  const probe = (file, text) => {
    const key = file + "\0" + text;
    if (fingerprints.has(key)) return fingerprints.get(key);
    const result = run(file, text + "\n" + openProbe);
    const fingerprint = result.status !== 0 ? {
      error: result.error?.message || result.stdout?.split("\n")
        .filter(line => !line.startsWith("DEF_PATH_OPEN ")).join("\n").trim() || result.stderr,
    } : { rows: result.stdout.split("\n")
      .filter(line => line.startsWith("DEF_PATH_OPEN "))
      .map(line => normalizeFingerprintRow(line, file))
      .sort().join("\n") };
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
    const before = requireRows(sourceRel, original);
    const targetRows = requireRows(targetRel, target);
    const prefix = `DEF_PATH_OPEN ${JSON.stringify(name)} `;
    const moved = targetRows.split("\n").find(row => row.startsWith(prefix));
    if (!moved || !before.split("\n").includes(moved)) {
      throw new Error(`Moving ${name} changes its elaborated type or value`);
    }
    if (existingTarget != null) {
      const oldRows = requireRows(targetRel, existingTarget);
      const newRows = new Set(targetRows.split("\n"));
      if (oldRows && oldRows.split("\n").some(row => !newRows.has(row))) {
        throw new Error("Moving the declaration changes existing target declarations");
      }
      const bridge = importEntries(source).find(entry => entry.module === targetModule);
      const legacy = !/^\s*module\s*$/m.test(original);
      const alreadyReexported = importEntries(original).some(entry =>
        entry.module === targetModule && (legacy || entry.prefix === "public import"));
      if (oldRows && (legacy || bridge?.prefix === "public import") && !alreadyReexported) {
        throw new Error("The compatibility import could expose existing target declarations to source callers");
      }
    }
    target = pruneOpens(target, text => probe(targetRel, text).rows, targetRows);
    const sourceModule = sourceRel.replace(/\.lean$/, "").split(path.sep).join(".");
    const oldTargetImports = new Set(importEntries(existingTarget ?? "")
      .filter(entry => entry.prefix.includes("public")).map(entry => entry.module));
    const dependsOnSource = text => {
      const seen = new Set();
      const pending = importEntries(text).map(entry => entry.module);
      while (pending.length) {
        const module = pending.pop();
        if (module === sourceModule) return true;
        if (seen.has(module)) continue;
        seen.add(module);
        pending.push(...(repoLocalImports(module) ?? []));
      }
      return false;
    };
    if (dependsOnSource(target)) throw new Error(`The target imports its source module ${sourceModule}`);
    target = minimizeImports(target, text => !dependsOnSource(text) && probe(targetRel, text).rows === targetRows, {
      dependencies: entry => entry.prefix.includes("meta") ? [] :
        repoLocalImports(entry.module, { publicOnly: entry.prefix === "public import" }),
      keep: entry => entry.prefix.includes("public") && oldTargetImports.has(entry.module),
    });
    const built = run(targetRel, target, ["-o", artifact(targetRel)]);
    if (built.status !== 0) throw new Error(`Could not build temporary target: ${built.error?.message || built.stdout || built.stderr}`);
    const sourceRows = requireRows(sourceRel, source);
    // Rows of the moved declaration (including its `name.*` auxiliaries) and of
    // compiler-generated `match_N` auxiliaries are not stable across the move:
    // Lean shares those auxiliaries between declarations, so their owning prefix
    // and counter shift when the declaration leaves the module.
    const rowName = row => {
      const match = /^DEF_PATH_OPEN ("(?:[^"\\]|\\.)*") /.exec(row);
      return match ? JSON.parse(match[1]) : "";
    };
    const ignoredRow = row => {
      const rowDef = rowName(row);
      return rowDef === name || rowDef.startsWith(name + ".") ||
        rowDef.split(".").some(part => part.startsWith("match_"));
    };
    const originalRows = new Set(before.split("\n"));
    const remainingRows = new Set(sourceRows ? sourceRows.split("\n") : []);
    if ([...remainingRows].some(row => !originalRows.has(row) && !ignoredRow(row)) ||
        [...originalRows].some(row => row && !ignoredRow(row) && !remainingRows.has(row))) {
      throw new Error("Moving the declaration changes elaborated declarations in the source file");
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

/** Insert `(public) import <module>` into the leading import block if absent. */
function ensureImport(source, moduleName, publicly = false) {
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
  const header = imports.length ? imports.map((m) => `public import ${m}`).join("\n") + "\n\n" : "";
  return `module\n\n${header}@[expose] public section\n\n${block}\n`;
}

/**
 * Crack-down import minimization: copy the source imports, then repeatedly
 * replace an import with the imports it hides (the `public import`s in its own
 * file) whenever the narrower set still compiles. Descends until an import is a
 * leaf (no repo-local file) or cannot be narrowed without breaking the build.
 * A separate `node scripts/prune_import.mjs <file>` run can remove unused imports.
 */
export function crackDownImports(seed, block) {
  const dir = fs.mkdtempSync(path.join(REPO_ROOT, "tmp", "crackdown-"));
  const probe = path.join(dir, "Probe.lean");
  const original = moduleSourceFor([...new Set(seed)], block);
  const compiles = text => {
    fs.writeFileSync(probe, text, "utf8");
    return spawnSync("lake", ["env", "lean", probe], {
      cwd: REPO_ROOT,
      encoding: "utf8",
      maxBuffer: 200 * 1024 * 1024,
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
 * retain its imports as well. Use crack-down to try replacing imports with
 * narrower dependencies and deleting redundant imports. Accept a change only
 * when the target elaborates, the moved declaration retains its elaborated
 * type and body, and the existing target's behavior is preserved.
 *
 * For the source, start with its original imports and remove the moved
 * declaration. Add an import of the finalized target if the remaining source
 * needs it. Use `public import` if callers must still reach the moved
 * declaration through the source, even when the source has no local use of it.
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
  const defIndex = children.findIndex((command) => {
    const def = unwrappedCommand(command);
    return cls(def) === "Lean_def" && def.line === info.line;
  });
  if (defIndex < 0) {
    return { moved: false, reason: `def ${defName} not found at line ${info.line}`, info };
  }
  const docLine = precedingDocLine(children, defIndex);
  const nextLine = nextSiblingLine(children, defIndex);
  const { startIdx, endIdx, block } = extractDefBlock(source, children[defIndex].line, docLine, nextLine);
  const context = moveContext(children, defIndex);
  const trimmedBlock = [
    ...(context.namespace ? [`namespace ${context.namespace}`, ""] : []),
    ...context.opens.map(open => `${open} in`),
    block.trimEnd(),
    ...(context.namespace ? ["", `end ${context.namespace}`] : []),
  ].join("\n");

  const lines = source.split("\n");
  const newSourceLines = collapseBlankRun(
    [...lines.slice(0, startIdx), ...lines.slice(endIdx)],
    startIdx,
  );
  const newSource = newSourceLines.join("\n");

  const tgtModule = info.expected.replace(/\.lean$/, "").replace(/\//g, ".");
  const sourceIsModule = /^\s*module\s*$/m.test(source);
  const isPrivate = /\bprivate\s+(?:(?:noncomputable|unsafe|partial)\s+)*def\b/.test(block);
  let sourceWithImport = ensureImport(newSource, tgtModule, sourceIsModule && !isPrivate);

  const created = !fileExists(targetAbs);
  const existingTarget = created ? null : fs.readFileSync(targetAbs, "utf8");
  let targetSource = existingTarget ?? (sourceIsModule ? "module\n\n@[expose] public section\n" : "");
  for (const entry of importEntries(source)) {
    if (importEntries(targetSource).some(other =>
      other.module === entry.module && other.prefix === entry.prefix)) continue;
    const lines = targetSource.split("\n");
    const last = importEntries(targetSource).at(-1)?.index ??
      lines.findIndex(line => /^\s*module\s*$/.test(line));
    lines.splice(last + 1, 0, entry.line);
    targetSource = lines.join("\n");
  }
  let tgt = targetSource.trimEnd() + "\n\n" + trimmedBlock + "\n";
  if (!options.dryRun) {
    const verified = verifyMove(
      source, sourceWithImport, tgt, path.relative(REPO_ROOT, abs), info.expected,
      info.name, existingTarget, tgtModule,
    );
    sourceWithImport = verified.source;
    tgt = verified.target;
  }

  if (!options.dryRun) {
    fs.mkdirSync(path.dirname(targetAbs), { recursive: true });
    fs.writeFileSync(abs, sourceWithImport, "utf8");
    fs.writeFileSync(targetAbs, tgt, "utf8");
  }

  const srcModule = leanFilePathToModule(abs) ?? info.actual.replace(/\.lean$/, "").replace(/\//g, ".");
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
        "Usage: node scripts/defPath.mjs [--json|--table] [--def <name>] [--move [--dry-run|--no-build|--build-all]] <file.lean>",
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
