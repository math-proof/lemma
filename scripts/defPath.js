/**
 * Canonical module path of a `def`, `abbrev`, or `theorem`, and a placement
 * lint for the `Def/`, `Abbrev/`, and `Theorem/` trees. `lemma` (`LeanLemma`) is not discovered.
 *
 * The path scheme is
 *
 *   <Root>/ClassType/ReturnType/Arg0Type/Arg1Type/….lean
 *
 * where `<Root>` is `Def` for `def`, `Abbrev` for `abbrev`, and `Theorem` for `theorem`.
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
 *   node scripts/defPath.js [--json|--table] [--def <name>] <file.lean>
 *
 * The default output is one `√` / `×` line per declaration; `--table` renders a
 * markdown table. A `×` means the file is not at the path the rule prescribes.
 *
 * To relocate a declaration to its prescribed path, use `scripts/defMove.js`:
 *   node scripts/defMove.js --def <name> [--dry-run|--no-build|--build-all] <file.lean>
 */
import fs from "fs";
import path from "path";
import { pathToFileURL } from "url";
import { compile } from "../server/parser/lean.js";
import { REPO_ROOT } from "../server/lean/modulePath.js";
import { cls, unwrapParen } from "./lemmaSection.js";
import { json2dag, dag2suggession, json2pathPatterns } from "../server/parser/lean/json2regex.js";
import { isMathVariable } from "../server/parser/lean/utility.js";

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
  // `isMathVariable` accepts every single Unicode letter, including concrete
  // numerals (`ℕ`, `ℤ`, …), so the alias map must be consulted first.
  if (Object.hasOwn(UNICODE_TYPE_ALIASES, text)) return UNICODE_TYPE_ALIASES[text];
  if (isMathVariable(text)) return "Type";
  return text;
}

/** Type variables are elided from path tokens. Concrete Unicode numerals are
 *  single letters too, so they must not be mistaken for variables. */
function isElidedTypeVariable(text) {
  return isMathVariable(text) && !Object.hasOwn(UNICODE_TYPE_ALIASES, text);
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
/** Temporarily spell signature-bound math variables as an underscore-prefixed
 *  name so `toJSON` renders them as holes instead of constant heads (`π` ⇒
 *  `Pi`, `I` literal). A `toJSON({ binders })` call would flip every `x ^ 2` to
 *  `Square` as well. Field names (`x.foo`'s `foo`) are property names, not
 *  variable references. */
function withElidedTokens(node, names, fn) {
  const bound = new Set(names);
  const tokens = [];
  const seen = new WeakSet();
  (function collect(n) {
    if (!n || typeof n !== "object" || seen.has(n)) return;
    if (cls(n) === "LeanToken") {
      const parent = n.parent;
      const isFieldName = parent && cls(parent) === "LeanProperty" && parent.rhs === n;
      if (!isFieldName && bound.has(n.text) && isElidedTypeVariable(n.text)) tokens.push(n);
      return;
    }
    seen.add(n);
    for (const child of n.args || []) collect(child);
  })(node);
  const saved = tokens.map((token) => token.text);
  for (const token of tokens) token.text = "_α";
  try {
    return fn();
  } finally {
    tokens.forEach((token, i) => {
      token.text = saved[i];
    });
  }
}

function fingerprintToken(node, binders) {
  if (typeof node.toJSON !== "function") return "";
  const json = binders?.length
    ? withElidedTokens(node, binders, () => node.toJSON())
    : node.toJSON();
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
function structToken(node, binders) {
  const n = ungroup(node);
  if (!n) return "";
  const kind = cls(n);
  if (kind === "LeanToken") return isElidedTypeVariable(n.text) ? "" : tokenClassName(n.text);
  // Dotted name: the last segment is the head (`Lean.Expr` ⇒ `Expr`).
  if (kind === "LeanProperty" || kind === "LeanGet") {
    const args = (n.args || []).filter((a) => cls(a) !== "LeanLineComment");
    return structToken(args[args.length - 1], binders);
  }
  if (kind === "LeanStatements" || kind.startsWith("LeanArgs")) {
    const parts = (n.args || []).filter((a) => a && cls(a) !== "LeanLineComment");
    if (parts.length === 1) return structToken(parts[0], binders);
    // Comments would leak into `toJSON`, so only fingerprint a clean list.
    const token = parts.length === (n.args || []).length ? fingerprintToken(n, binders) : "";
    return token || parts.map((part) => structToken(part, binders)).join("");
  }
  // Arrows, operators, products, … are all named by the fingerprint.
  return fingerprintToken(n, binders);
}

/**
 * Class token used as a path component for a type expression.
 * `Fin n → α` ⇒ `FunctionFin`, `Fin (m * n) → α` ⇒ `FunctionFinMul`, `α → β` ⇒
 * `Function`, `α → β → γ` ⇒ `Function_Function`, `List α` ⇒ `List`,
 * `n = n'` ⇒ `Eq`; a bare type variable ⇒ `Type`, `ℕ` ⇒ `Nat`.
 * `binders` lists the names bound in the enclosing signature, so a bound
 * variable that doubles as a constant head (`π` ⇒ `Pi`) is still elided.
 */
export function classNameOfType(node, binders) {
  if (!node) return "";
  const token = structToken(node, binders);
  return token === "" ? "Type" : token;
}

/**
 * Outermost constructor of a type. `pathToken` is the key the parser emits in
 * `toJSON`, so `¬a ≍ b` ⇒ `Not`, `Fin n → α` ⇒ `Function`, `Nat.Prime` ⇒ `Prime`
 * need no kind → name table and no DAG round-trip.
 */
function fingerprintHead(node) {
  const token = typeof node?.pathToken === "string" ? node.pathToken : "";
  return token && /^\p{L}[\p{L}\p{N}_']*$/u.test(token) ? tokenClassName(token) : "";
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
  if (kind === "LeanToken") return isElidedTypeVariable(n.text) ? "" : tokenClassName(n.text);
  if (kind === "LeanProperty" || kind === "LeanGet") {
    const args = (n.args || []).filter((a) => cls(a) !== "LeanLineComment");
    return headClassOf(args[args.length - 1]);
  }
  if (kind === "LeanStatements" || kind.startsWith("LeanArgs")) {
    return headClassOf(firstMeaningful(n.args));
  }
  return fingerprintHead(n);
}

function binderNameCount(node) {
  const kind = cls(node);
  if (kind === "LeanLineComment" || kind === "LeanBlockComment" || kind === "LeanCaret") return 0;
  if (isGroup(node) || kind === "LeanStatements") {
    return (node.args || []).reduce((count, name) => count + binderNameCount(name), 0);
  }
  return node ? 1 : 0;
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
  const bound = binderNames(names);
  return Array.from({ length: count }, () => ({ kind, typeNode, names: bound }));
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

/** Name, explicit binders and return type of a `def`/`abbrev` node. */
export function defSignature(defNode) {
  const args = defNode.args || [];
  const assignment = args.find(
    (a) => cls(a) === "LeanAssign" || cls(a) === "LeanRightarrow" || cls(a) === "LeanDeclarationEquations",
  );
  // Some equation bodies (notably tactic quotations) are parsed as following
  // top-level nodes, leaving the signature's `LeanColon` directly on the def.
  const directColon = args.find(a => cls(a) === "LeanColon");
  const colon = directColon || assignment?.args?.find((a) => cls(a) === "LeanColon") || findColon(assignment);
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

/** Names of every variable bound in the declaration's signature binders. */
function boundVarNames(signature) {
  return (signature?.binders || []).flatMap((binder) => binder.names || []);
}

function componentsFor(namespace, signature) {
  const { explicit, returnNode } = signature;
  if (!returnNode) return null;
  const bound = boundVarNames(signature);
  const returnClass = classNameOfType(returnNode, bound);
  const argClass = (binder) => classNameOfType(binder.typeNode, bound);
  const argHead = (binder) => headClassOf(binder.typeNode);
  const names = String(namespace ?? "").split(".").filter(Boolean);
  const qualifier = names.at(-1) || "";
  // The explicit argument that is an instance of the declaration's class: the
  // innermost namespace component that names a binder head. This catches a
  // class named by an enclosing namespace, e.g. `SEq.cast.comm (h : SEq a b)`
  // resolves `SEq` (namespace `SEq.cast`) instead of the leaf `cast`.
  let classAt = -1;
  for (let k = names.length - 1; k >= 0 && classAt < 0; k--) {
    classAt = explicit.findIndex((binder) => namespacesMatch(names[k], argHead(binder)));
  }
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
  LeanDef: "Def",
  LeanAbbrev: "Abbrev",
  LeanTheorem: "Theorem",
};

/**
 * `Def/FunctionFin/FunctionFin/Function.lean` for a `Function.map` definition;
 * abbrev and theorem signatures use the same components under `Abbrev/` and
 * `Theorem/`.
 * `namespace` may be dotted (`SEq.cast`) or a bare component (`List`).
 */
export function suggestedDefPath(namespace, signature, kind = "LeanDef") {
  const result = componentsFor(namespace, signature);
  if (!result || !result.components.length) return null;
  const root = DECLARATION_ROOTS[kind] || "Def";
  return { ...result, path: [root, ...result.components].join("/") + ".lean" };
}

const DECLARATION_KINDS = new Set(Object.keys(DECLARATION_ROOTS));

/** `def`, `abbrev`, and `theorem` have a name/binder/type/value signature. */
export function isDefLike(node) {
  return DECLARATION_KINDS.has(cls(node));
}

/**
 * Parse source for declaration discovery without changing line boundaries.
 * The parser does not yet accept `meta def` or `public meta import`; replacing
 * only that modifier with spaces preserves every source position and leaves
 * extraction/writes to operate on the original text.
 */
export function compileForDefPath(source) {
  const unsupportedMeta = /^(\s*(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec)\s+)*)meta(?=\s+(?:def|theorem|lemma|abbrev|instance|structure|class|axiom|opaque|inductive|coinductive|syntax|macro|initialize|import|section)\b)/gm;
  return compile(String(source).replace(unsupportedMeta, "$1    "));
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
 * Every `def`, `abbrev`, or `theorem` of a Lean file with its prescribed and actual path.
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
  const ast = compileForDefPath(source);
  const actual = path.relative(options.root || REPO_ROOT, abs).replace(/\\/g, "/");
  const defs = [];
  walkModule(ast, (node, enclosing) => {
    const signature = defSignature(node);
    if (!signature || !signature.name) return;
    const fullName = [...enclosing, signature.name].filter(Boolean).join(".");
    if (options.def && options.def !== fullName && options.def !== signature.name) return;
    const namespace = fullName.split(".").slice(0, -1).join(".");
    const isTheorem = cls(node) === "LeanTheorem";
    // Unlike `def`, a theorem path starts with its class type and has no
    // meaningful root-namespace fallback. Fail instead of silently dropping
    // the empty namespace component and suggesting a bogus path.
    if (!namespace && isTheorem) {
      const declarationLine = node.firstToken?.()?.line ?? node.line;
      throw new Error(
        `theorem ${signature.name} must be declared inside a namespace (${actual}:${declarationLine})`,
      );
    }
    const suggestion = suggestedDefPath(namespace, signature, cls(node));
    const expected = suggestion?.path ?? null;
    defs.push({
      name: fullName,
      line: node.line,
      namespace,
      classType: suggestion?.classType ?? null,
      returnType: signature.returnNode
        ? classNameOfType(signature.returnNode, boundVarNames(signature))
        : null,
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

function cli() {
  const options = new Map();
  let file;
  const argv = process.argv.slice(2);
  try {
    for (let i = 0; i < argv.length; i++) {
      const arg = argv[i];
      if (arg === "--json" || arg === "--table") {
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
        "Usage: node scripts/defPath.js [--json|--table] [--def <name>] <file.lean>",
      );
    }
    const { defs, ok } = defPaths(file, { def: options.get("--def") });
    if (options.has("--json")) console.log(JSON.stringify({ defs, ok }, null, 2));
    else if (options.has("--table")) console.log(renderTable(defs));
    else console.log(renderLines(defs));
    if (!ok) process.exitCode = 1;
  } catch (e) {
    console.error(e.message || e);
    process.exitCode = 1;
  }
}

const isMain =
  process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();