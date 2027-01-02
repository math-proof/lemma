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
 * Prefer the rightmost uppercase-initial namespace component in this fallback
 * (Matrix.col.unexpand → Matrix). Otherwise use the last component.
 *
 * An occupied Abbrev path that indirectly imports the source cannot absorb
 * its upstream declaration. Likewise a required provider may depend on the
 * occupied path. Append the declaration name to break either cycle.
 * Direct imports remain eligible for defMove's verified consolidation.
 *
 * Usage:
 *   node scripts/defPath.js [--json|--table] [--def <name>] <file.lean>
 *
 * The default output is one `√` / `×` line per declaration; `--table` renders a
 * markdown table. A `×` means the file is not at the path the rule prescribes.
 *
 * To relocate a declaration to its prescribed path, use `scripts/defMove.js`:
 *   node scripts/defMove.js [--def <name>] [--dry-run|--no-build|--build-all] <file.lean>
 */
import fs from "fs";
import { moduleHeader } from "./prune_import.js";
import { declarationWarnings } from "./lint/declarationAttribute.js";
import os from "os";
import path from "path";
import { spawnSync } from "node:child_process";
import { pathToFileURL } from "url";
import { compile } from "../server/parser/lean.js";
import { REPO_ROOT } from "../server/lean/modulePath.js";
import { cls, unwrapParen, productShape } from "./lemmaSection.js";
import { json2dag, dag2suggession, json2pathPatterns } from "../server/parser/lean/json2regex.js";
import { isMathVariable } from "../server/parser/lean/utility.js";
import { binderCommand, blankLeanComments } from "./lint/scan.js";

function isGroup(n) {
  const c = cls(n);
  return c === "LeanArgsSpaceSeparated" || c === "LeanArgsNewLineSeparated" || c === "LeanArgsIndented";
}

function firstMeaningful(nodes) {
  return (nodes || []).find((n) => n && cls(n) !== "LeanLineComment") || null;
}

function nameText(node) {
  if (!node) return "";
  // In a declaration head, .{u, v} binds universes even when the name
  // starts lowercase and the expression parser does not see a namespace.
  if (cls(node) === "LeanProperty" && cls(node.rhs) === "LeanBrace") return nameText(node.lhs);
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
  "𝟙_": "TensorUnit",
  "𝟙": "Id",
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
      // Preserve the distinction before fingerprinting strips trailing underscores.
      if (!isFieldName && (n.text === "𝟙_" || n.text === "𝟙" ||
          (bound.has(n.text) && isElidedTypeVariable(n.text)))) tokens.push(n);
      return;
    }
    seen.add(n);
    for (const child of n.args || []) collect(child);
  })(node);
  const saved = tokens.map((token) => token.text);
  for (const token of tokens) token.text = UNICODE_TYPE_ALIASES[token.text] ?? "_α";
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
  const json = binders?.length || String(node).includes("𝟙")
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
  // `Name.{u, v}` is a universe application, not a projection: the brace is an
  // implementation detail, so the declared name supplies the class token.
  if (kind === "LeanProperty" && n.isUniverseApplication)
    return structToken(n.lhs, binders);
  // A dotted identifier rooted in a namespace contributes only its final
  // segment. For x.method or (expr).method keep the receiver in the same
  // fingerprint as a prefix application, including chained projections.
  if (kind === "LeanProperty") {
    let root = n.lhs;
    while (cls(root) === "LeanProperty") root = root.lhs;
    if (cls(root) !== "LeanToken" || isMathVariable(root.text) || !/^[\p{L}_«]/u.test(root.text))
      return fingerprintToken(n, binders);
  }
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
 * Argument token of an instance type, keeping a bare-identifier receiver.
 * `classNameOfType` drops the final segment's receiver for namespace-like
 * roots, which also drops lowercase identifiers such as `dualLattice.Adj` and
 * collapses distinct instance arguments into one `Adj` component. Use the
 * node's full fingerprint for those, e.g. `AdjDualLattice`; keep the ordinary
 * token for namespace-qualified names (`FruchtGraph.Adj` ⇒ `Adj`).
 */
export function receiverAwareTypeToken(node, binders) {
  const n = ungroup(node);
  if (cls(n) !== "LeanProperty" || n.isUniverseApplication)
    return classNameOfType(node, binders);
  let root = n.lhs;
  while (cls(root) === "LeanProperty") root = root.lhs;
  const namespaceRoot = cls(root) === "LeanToken" &&
    !isMathVariable(root.text) &&
    /^\p{Lu}[\p{L}\p{N}_]+$/u.test(root.text || "");
  if (namespaceRoot) return classNameOfType(node, binders);
  return fingerprintToken(n, binders) || classNameOfType(node, binders);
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
  if (kind === "LeanProperty" && n.isUniverseApplication) return headClassOf(n.lhs);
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

/** Signature `LeanColon` of a declaration header (equation-compiler `def`s put
 *  it under a `LeanRightarrow`/`LeanCond` instead of a `LeanAssign`). Binder
 *  groups contain their own `LeanColon`s for `(x : A)`; never descend into them. */
function findSignatureColon(node) {
  if (!node || typeof node !== "object") return null;
  const kind = cls(node);
  if (kind === "LeanColon") return node;
  if (kind === "LeanParenthesis" || kind === "LeanBrace" || kind === "LeanBracket") return null;
  for (const child of node.args || []) {
    const found = findSignatureColon(child);
    if (found) return found;
  }
  return null;
}

function parseHeaderHead(head) {
  if (isGroup(head)) {
    const children = (head.args || []).filter((a) => cls(a) !== "LeanLineComment");
    const nameNode = firstMeaningful(children);
    const index = children.indexOf(nameNode);
    const binders = [];
    for (const child of children.slice(index + 1)) collectBinders(child, binders);
    return { nameNode, binders };
  }
  return { nameNode: head, binders: [] };
}

/** Header node of an omitted-return declaration (`def f (x : A) := …`). */
function omittedHeaderNode(assignment) {
  if (!assignment) return null;
  let node = firstMeaningful(assignment.args);
  while (node && (cls(node) === "LeanRightarrow" || cls(node) === "LeanCond")) {
    node = firstMeaningful(node.args);
  }
  return node;
}

/** Name, explicit binders and return type of a `def`/`abbrev` node. The return
 *  type is `null` when the declaration omits its type annotation. */
export function defSignature(defNode) {
  const args = defNode.args || [];
  // `def x : Foo where …` is structure-instance sugar for `def x : Foo := { … }`.
  // The parser keeps both as a binary node whose left side is the signature, but
  // the `where` spelling is a `LeanWhere` rather than a `LeanAssign`. Without it
  // the declaration has no body node here, so it vanishes from `defPaths` and
  // defMove.js reports `No classifiable first def`.
  const assignment = args.find(
    (a) => cls(a) === "LeanAssign" || cls(a) === "LeanWhere" ||
      cls(a) === "LeanRightarrow" || cls(a) === "LeanDeclarationEquations",
  );
  // Some equation bodies (notably tactic quotations) are parsed as following
  // top-level nodes, leaving the signature's `LeanColon` directly on the def.
  const directColon = args.find((a) => cls(a) === "LeanColon");
  // In a `:=` or `where` declaration only the left side can contain the
  // signature. A typed Σ binder or a local annotation on the right belongs to
  // the body.
  const signedOnLeft = cls(assignment) === "LeanAssign" || cls(assignment) === "LeanWhere";
  const colon = directColon || (signedOnLeft
    ? findSignatureColon(assignment.lhs)
    : assignment?.args?.find(a => cls(a) === "LeanColon") || findSignatureColon(assignment));
  if (!colon) {
    const header = omittedHeaderNode(assignment);
    if (!header) return null;
    const { nameNode, binders } = parseHeaderHead(header);
    if (!nameNode) return null;
    return {
      name: nameText(nameNode),
      binders,
      explicit: binders.filter((b) => b.kind === "explicit"),
      returnNode: null,
    };
  }
  const [head, ...rest] = colon.args || [];
  const parsedHead = parseHeaderHead(head);
  const nameNode = parsedHead.nameNode;
  const binders = [...parsedHead.binders];
  const meaningfulRest = (rest || []).filter((a) => cls(a) !== "LeanLineComment");
  const writtenResult = meaningfulRest.at(-1);
  let returnNode = writtenResult;
  for (const child of meaningfulRest.slice(0, -1)) collectBinders(child, binders);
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
    writtenResult,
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
    const qualifier = names.findLast(name => /^[A-Z]/.test(name)) ?? names.at(-1);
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

// Escape outputs start with `U` and consist of ASCII alphanumerics or
// `_` + exactly six hexadecimal digits per escaped codepoint.
const ESCAPE_SHAPE_RE = /^U(?:[A-Za-z0-9]|_[0-9A-Fa-f]{6})+$/;
const ESCAPE_GROUP_RE = /_[0-9A-Fa-f]{6}/;

/**
 * Encode one proposed module/path segment into a stable ASCII segment.
 *
 * The classifier can emit Unicode tokens (`FractionalIdealA⁰`, `≅`, `𝔥`)
 * that cannot be Lean module names. Plain ASCII segments are returned
 * byte-identically so existing destinations do not move. A segment that
 * already looks like an escape output is re-encoded, which keeps the mapping
 * injective across the ASCII/Unicode branches (otherwise the raw ASCII
 * segment `U_002070` and the Unicode segment `⁰` would collide).
 *
 * The encoding is deterministic and lossless: inside an escaped segment every
 * codepoint outside `[A-Za-z0-9]` (including the underscore itself, so escape
 * groups are unambiguous and fixed-width) becomes `_HHHHHH`. ASCII-only
 * segments never enter this branch unless they already look like an escape
 * output or still contain a raw `@`, so historical ASCII destinations are
 * byte-identical apart from the explicit-marker normalization below.
 *
 * A single leading `@` is Lean's explicit-argument marker, not part of the
 * head symbol (`@LinearEquiv` names `LinearEquiv` with implicits explicit), so
 * exactly one leading marker is dropped before encoding. A lone `@` is data
 * and is encoded; any `@` surviving after that strip is encoded as `_000040`
 * because a raw `@` makes the destination module unimportable. The only
 * intentional collision is `@Foo` with `Foo`; two distinct non-marker inputs
 * still cannot collide.
 */
export function asciiPathSegment(raw) {
  let text = String(raw ?? "");
  // Lean explicit-argument marker on a head symbol: drop exactly one leading @.
  // A lone "@" has no name after it, so leave it for the encoder.
  if (text.length > 1 && text[0] === "@") text = text.slice(1);
  if (!text.includes("@") &&
      /^[\x00-\x7F]*$/.test(text) &&
      !(ESCAPE_SHAPE_RE.test(text) && ESCAPE_GROUP_RE.test(text))) {
    return text;
  }
  let out = "U";
  for (const ch of text) {
    const cp = ch.codePointAt(0);
    if (cp < 0x80 && /[A-Za-z0-9]/.test(ch)) out += ch;
    else out += "_" + cp.toString(16).toUpperCase().padStart(6, "0");
  }
  return out;
}

/** Apply {@link asciiPathSegment} to every `/`-separated segment of a proposed `.lean` path. */
export function asciiModulePath(destination) {
  const text = String(destination ?? "");
  const suffix = text.endsWith(".lean") ? ".lean" : "";
  const stem = suffix ? text.slice(0, -".lean".length) : text;
  return stem.split("/").map(asciiPathSegment).join("/") + suffix;
}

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
  // Encode at path assembly only: raw `components` stay available for the
  // advisory warning logic, while every proposed destination is ASCII-only.
  const segments = [root, ...result.components].map(asciiPathSegment);
  return { ...result, path: segments.join("/") + ".lean" };
}

const leanReceiverTypes = new Set(["TSyntax", "Syntax", "Expr", "Name", "Environment", "Level", "MessageData"]);
const resultWrappers = new Set(["MacroM", "Option", "Except", "IO", "MetaM", "TermElabM"]);

// This view is advisory only. Peel the outer telescope, never an arrow
// inside a parameter, and keep implicit domains out of receiver selection.
function receiverSignature(signature) {
  const explicit = [];
  function input(binder) {
    const domain = binder.typeNode;
    if (["LeanBrace", "LeanBracket"].includes(cls(domain))) return;
    explicit.push(...(bindersOf(domain) ?? [binder]));
  }
  signature.explicit.forEach(input);
  let result = ungroup(signature.returnNode);
  // Decorated arrows such as →ₗ[K] construct a linear map, not a binder.
  while (isArrow(result) && !result.subscript && !result.modifier) {
    input({typeNode: result.lhs});
    result = ungroup(result.rhs);
  }
  return { ...signature, explicit, returnNode: result };
}

// Only descend through known type constructors and plain arrows. A type
// family may erase its index, and an expression like Fin (g n) need not
// determine n. Stop at dependent arrows to avoid shadowing.
const rigidInputTypes = new Set(["Fin", "Vector", "List", "Option", "Prod", "Sum", "Array", "Matrix"]);

function inferableInputWarnings(signature, warnings) {
  const inferable = new Set();
  const pending = new Map();
  const bound = new Set();
  function visit(node, witness) {
    const type = ungroup(node);
    if (cls(type) === "LeanToken") {
      const name = type.text;
      const binder = pending.get(name);
      if (!binder) return;
      pending.delete(name);
      inferable.add(name);
      warnings.push(`warning:${binder.line}: [inferable-parameter] Consider replacing \`(${name} : ${binder.type})\` with \`{${name} : ${binder.type}}\`. Lean can infer \`${name}\` from the type of \`${witness}\`. This simplifies calls and may change the canonical path.`);
    } else if (isArrow(type) && !type.modifier && !type.subscript && !bindersOf(type.lhs)) {
      visit(type.lhs, witness);
      visit(type.rhs, witness);
    } else if (cls(type) === "LeanArgsSpaceSeparated" && rigidInputTypes.has(type.args[0]?.text)
        && !bound.has(type.args[0].text)) {
      for (const arg of type.args.slice(1)) visit(arg, witness);
    }
  }
  const seen = new Set();
  for (const {kind, names, typeNode} of signature.binders) {
    if (!names?.length || seen.has(typeNode)) continue;
    seen.add(typeNode);
    const explicit = kind === "explicit" && cls(typeNode.parent?.parent) === "LeanParenthesis";
    if (explicit && pending.size) visit(typeNode, names[0]);
    for (const name of names) {
      bound.add(name);
      pending.delete(name);
      if (explicit) pending.set(name, {type: typeNode, line: typeNode.parent.parent.line});
    }
  }
  return inferable;
}

function receiverType(typeNode, leanOpen) {
  let type = ungroup(typeNode);
  while (isGroup(type) || cls(type) === "LeanStatements") type = ungroup(firstMeaningful(type.args));
  if (isArrow(type) && !type.subscript && !type.modifier) return "Function";
  if (cls(type) === "LeanProperty") return String(type);
  if (cls(type) !== "LeanToken") return;
  const head = headClassOf(type);
  return leanOpen && leanReceiverTypes.has(head) ? "Lean." + head : head;
}

function receiverEvidence(node, byName) {
  function visit(expr) {
    if (!expr) return;
    const type = cls(expr);
    const subject = type === "LeanMatch" ? firstMeaningful(expr.args) :
      type === "LeanProperty" || type === "LeanGet" ? expr.lhs : null;
    const candidate = subject && byName.get(ungroup(subject)?.text);
    if (candidate) candidate.evidence |= type === "LeanMatch" ? 2 : 1;
    for (const child of expr.args ?? []) visit(child);
  }
  const body = node.args.find(a => ["LeanAssign", "LeanWhere", "LeanDeclarationEquations"].includes(cls(a)));
  for (const expr of body?.args.slice(1) ?? []) visit(expr);
}

function receiverNamespaceWarning(node, fullName, signature, current, leanOpen, inferable) {
  if (cls(node) !== "LeanDef" || !current || current.classType !== null) return;
  const globalDef = !fullName.includes(".");
  const bound = new Set(boundVarNames(signature));
  const view = receiverSignature(signature);
  const candidates = new Map(), byName = new Map();
  for (const { typeNode, names } of view.explicit) {
    const qualifier = receiverType(typeNode, leanOpen);
    if (!qualifier || ["Type", "Prop", "Sort"].includes(qualifier)) continue;
    if (!/^[\p{L}_][\p{L}\p{N}_']*(?:\.[\p{L}_][\p{L}\p{N}_']*)*$/u.test(qualifier) ||
        bound.has(qualifier.split(".")[0])) continue;
    if (!candidates.has(qualifier)) {
      const candidate = suggestedDefPath(qualifier, view);
      if (!candidate?.classType) continue;
      candidates.set(qualifier, { qualifier, path: candidate.path, evidence: 0, indexOnly: true });
    }
    // A namespace can supply both an inferred index and independent data.
    if (!names?.length || names.some(name => !inferable.has(name)))
      candidates.get(qualifier).indexOnly = false;
    for (const name of names ?? []) byName.set(name, candidates.get(qualifier));
  }
  if (!candidates.size) return;
  if ([...candidates.values()].some(c => !c.indexOnly))
    for (const [key, candidate] of candidates) if (candidate.indexOnly) candidates.delete(key);
  let result = view.returnNode;
  while (isGroup(result) && resultWrappers.has(headClassOf(result)))
    result = ungroup(result.args.at(-1));
  const target = receiverType(result, leanOpen);
  if (candidates.size > 1) receiverEvidence(node, byName);
  const ranked = [...candidates.values()].sort((a, b) =>
    Number(b.qualifier === target) - Number(a.qualifier === target) ||
    b.evidence - a.evidence || a.path.length - b.path.length);
  const best = ranked[0];
  const leaf = fullName.split(".").at(-1);
  const peers = ranked.filter(c => c.evidence === best.evidence && best.qualifier !== target);
  if (peers.length > 1) {
    const choices = peers.map(c => "`def " + c.qualifier + "." + leaf + "`");
    return `warning:${node.line}: [def-receiver-namespace] possible receiver namespaces for ${leaf}: ${choices.join(" or ")}`;
  }
  const actual = suggestedDefPath(best.qualifier, signature);
  if (!actual?.classType || (!globalDef && actual.path.length >= current.path.length))
    return `warning:${node.line}: [def-receiver-namespace] consider \`def ${best.qualifier}.${leaf}\` for the explicit input`;
  if (globalDef) {
    return `warning:${node.line}: [def-receiver-namespace] consider \`def ${best.qualifier}.${fullName}\` to enable dot notation and group the definition under \`${actual.path}\``;
  }
  const name = best.qualifier + fullName.slice(fullName.lastIndexOf("."));
  return `warning:${node.line}: [shorter-def-namespace] consider \`def ${name}\` outside any enclosing namespace`;
}

const DECLARATION_KINDS = new Set(Object.keys(DECLARATION_ROOTS));

/** `def`, `abbrev`, and `theorem` have a name/binder/type/value signature. */
export function isDefLike(node) {
  return DECLARATION_KINDS.has(cls(node));
}

/**
 * Parse source for declaration discovery without changing line boundaries.
 * The parser does not yet accept `meta def` or `public meta import`; replacing
 * only that modifier preserves declaration lines and leaves
 * extraction/writes to operate on the original text.
 */
export function compileForDefPath(source) {
  const unsupportedMeta = /^([ \t]*(?:(?:public|private|protected|noncomputable|unsafe|partial|nonrec)[ \t]+)*)meta([ \t]+)((?:(?:partial|unsafe|nonrec|noncomputable)[ \t]+)*(?:def|theorem|lemma|abbrev|instance|structure|class|axiom|opaque|inductive|coinductive|syntax|macro|initialize|import|section))\b/gm;
  // Blanking a leading meta indents the command into the preceding def.
  // Move its padding after the keyword so names retain their columns.
  const normalized = String(source).replace(unsupportedMeta, "$1$3$2    ");
  try {
    return compile(normalized);
  } catch (error) {
    // The `let` word case in server/parser/lean/base.js appends the tactic node
    // and then dereferences it without checking that the append succeeded, so a
    // line comment heading an `if … then` branch crashes the parse:
    //     if h : p then
    //       -- why
    //       let v := …
    // Comments never determine a canonical path, so retry with them blanked;
    // that keeps every line and column. Any other parse error stays visible.
    if (!(error instanceof TypeError) || !/reading 'parent'/.test(error.message)) throw error;
    try {
      return compile(blankLeanComments(normalized));
    } catch {
      throw error;
    }
  }
}

function isNamespaceTrivia(node) {
  return isBodyTrivia(node) || cls(node) === "LeanDocString";
}

/** Commands inside a namespace that do not count as declarations for the single-def check. */
function isNonDeclarationCommand(node) {
  const c = cls(node);
  if (c === "LeanOpen" || c === "LeanAttribute" || c === "LeanSetOption" || c === "LeanImport") return true;
  if (c === "LeanArgsSpaceSeparated") {
    const first = (node.args || []).find((a) => a && !isNamespaceTrivia(a));
    const head = cls(first) === "LeanToken" ? first.text : "";
    return !!binderCommand(head);
  }
  return false;
}

function walkModule(ast, visit) {
  const stack = [];
  const leanOpens = [false];
  const opensLean = node => cls(node) === "LeanOpen" &&
    /^open\s+(?:[\w.]+\s+)*Lean(?:\s+in)?$/.test(String(node).split("\n")[0].trim());
  const scopes = [];
  const singleDefNamespaces = new Map();
  for (const node of ast.args || []) {
    const c = cls(node);
    if (c === "LeanNamespace") {
      const name = namespaceName(node);
      leanOpens.push(leanOpens.at(-1) || name === "Lean" || name.startsWith("Lean."));
      stack.push(name);
      scopes.push({ kind: "namespace", name, node, items: [] });
      continue;
    }
    if (c === "LeanSection") {
      leanOpens.push(leanOpens.at(-1));
      stack.push("");
      scopes.push({ kind: "section", items: [] });
      continue;
    }
    if (c === "LeanEnd") {
      if (leanOpens.length > 1) leanOpens.pop();
      stack.pop();
      const scope = scopes.pop();
      if (!scope) continue;
      const parent = scopes[scopes.length - 1];
      if (scope.kind === "section") {
        if (parent) parent.items.push(...scope.items);
      } else {
        if (scope.items.length === 1 && scope.items[0].kind === "def") {
          singleDefNamespaces.set(scope.items[0].node, { line: scope.node.line, name: scope.name });
        }
        if (parent) parent.items.push({ kind: "namespace" });
      }
      continue;
    }
    if (isNamespaceTrivia(node)) continue;
    const top = scopes[scopes.length - 1];
    if (top && !isNonDeclarationCommand(node)) {
      const declaration = unwrappedCommand(node);
      top.items.push({ kind: cls(declaration) === "LeanDef" ? "def" : "other", node: declaration });
    }
    const declaration = unwrappedCommand(node);
    if (!node.local && opensLean(node)) leanOpens[leanOpens.length - 1] = true;
    if (isDefLike(declaration)) visit(declaration, stack.filter(Boolean), leanOpens.at(-1) || opensLean(node));
  }
  return singleDefNamespaces;
}

export function unwrappedCommand(node) {
  while (node.localCommand) node = node.localCommand;
  return node;
}

// Inspect written signature types only. Body expressions do not determine placement.
export function matrixNotationWarnings({ explicit, binders, returnNode }) {
  const warnings = [];
  const seen = new Set();
  const atom = (n) => ["LeanToken", "LeanProperty", "LeanParenthesis"].includes(cls(n))
    ? String(n) : `(${n})`;
  function visit(node) {
    if (!node || seen.has(node)) return;
    seen.add(node);
    if (cls(node) === "LeanPow") {
      const dims = productShape(node);
      if (dims) {
        const fin = d => `(Fin ${/^[\p{L}\p{N}_'.]+$/u.test(d) ? d : "(" + d + ")"})`;
        const expanded = dims.length === 2
          ? `Matrix ${dims.map(fin).join(" ")} ${atom(node.lhs)}`
          : `NDArray ${atom(node.lhs)} [${dims.join(", ")}]`;
        warnings.push(`warning:${node.line}: [matrix-notation] Write ${expanded} instead of ${node} because notation can change the canonical path.`);
      }
    }
    for (const child of node.args || []) visit(child);
  }
  for (const binder of explicit ?? binders) visit(binder.typeNode);
  visit(returnNode);
  return warnings;
}

/** `R[T;T⁻¹]` is valid Lean notation but classifies differently from `LaurentPolynomial R`. */
export function laurentNotationWarnings(node) {
  const warnings = [];
  const seen = new Set();
  function visit(current) {
    if (!current || seen.has(current)) return;
    seen.add(current);
    if (cls(current) === "LeanGet") {
      const [base, index] = current.args || [];
      if (base && cls(index) === "LeanSemicolon" &&
          String(index).replace(/\s+/g, "") === "T;T⁻¹") {
        warnings.push(
          `warning:${current.line}: [laurent-notation] Write (LaurentPolynomial ${String(base).trim()}) instead of ${String(current).trim()} because notation can change the canonical path.`,
        );
      }
    }
    for (const child of current.args || []) visit(child);
  }
  visit(node);
  return warnings;
}

function isBodyTrivia(node) {
  const c = cls(node);
  return c === "LeanCaret" || c === "LeanLineComment" || c === "LeanBlockComment";
}

/**
 * A `def` body written as a tactic block whose final top-level tactic is
 * `exact` (including `:= by exact e`) should use term mode instead:
 * `def foo … :=` with the term at the body indentation, without `by` / `exact`.
 * Shared by `defPath.js` and the lint AST rule (`lint/astRules.js`).
 */
export function defBodyExactWarning(defNode) {
  if (cls(defNode) !== "LeanDef") return null;
  const assignment = (defNode.args || []).find((a) => cls(a) === "LeanAssign");
  const byNode = (assignment?.args || []).find((a) => cls(a) === "LeanBy");
  if (!byNode) return null;
  const body = byNode.arg ?? byNode.args?.[0];
  let exact = null;
  if (cls(body) === "LeanTactic" && body.tacticName === "exact") exact = body;
  else if (cls(body) === "LeanStatements") {
    const statements = (body.args || []).filter((a) => a && !isBodyTrivia(a));
    const last = statements[statements.length - 1];
    if (last && cls(last) === "LeanTactic" && last.tacticName === "exact") exact = last;
  }
  if (!exact) return null;
  const arg = (exact.args || []).find((a) => a && !isBodyTrivia(a));
  if (!arg) return null;
  let term = String(arg).replace(/\s+/g, " ").trim();
  if (term.length > 60) term = `${term.slice(0, 59)}…`;
  const message = `the def body ends with \`exact\`: use term mode — \`… :=\` (no \`by\`), drop \`exact\`, and write the term at the body indentation (e.g. \`  ${term}\`)`;
  return {
    rule: "term-mode-exact",
    line: byNode.line,
    sameLine: exact.line === byNode.line,
    message,
    info: `[term-mode-exact] ${message}`,
  };
}

const inferenceCache = new Map();

function leanEnvironment() {
  const env = { ...process.env };
  const elanBin = path.join(os.homedir(), ".elan", "bin");
  if (fs.existsSync(elanBin)) {
    env.PATH = `${elanBin}${path.delimiter}${env.PATH || ""}`;
  }
  return env;
}

/** Parse one `#check <fullName>` signature line (`name.{u} binders : Return`)
 *  into the return-type AST node used by the classifier. */
function returnNodeFromCheck(fullName, text) {
  let rest = String(text || "").trim();
  if (!rest || !rest.startsWith(fullName)) return null;
  rest = rest.slice(fullName.length).trimStart();
  if (rest.startsWith(".{")) {
    let depth = 0;
    let end = -1;
    for (let i = 1; i < rest.length; i++) {
      if (rest[i] === "{") depth++;
      else if (rest[i] === "}") {
        depth--;
        if (depth === 0) {
          end = i;
          break;
        }
      }
    }
    if (end < 0) return null;
    rest = rest.slice(end + 1).trimStart();
  }
  if (!rest) return null;
  try {
    const ast = compileForDefPath(`def __defPathProbe ${rest} := sorry\n`);
    const node = (ast.args || []).map(unwrappedCommand).find((n) => cls(n) === "LeanDef");
    return node ? defSignature(node)?.returnNode ?? null : null;
  } catch {
    return null;
  }
}

/** Infer omitted return annotations from the Lean compiler (`#check` output). */
function inferReturnNodes(source, requests) {
  const results = new Map();
  const names = [...new Set(requests)];
  if (!names.length) return results;
  let cache = inferenceCache.get(source);
  if (!cache) {
    cache = new Map();
    inferenceCache.set(source, cache);
  }
  const missing = names.filter((name) => !cache.has(name));
  if (missing.length) {
    const tmpRoot = path.join(REPO_ROOT, "tmp");
    fs.mkdirSync(tmpRoot, { recursive: true });
    const dir = fs.mkdtempSync(path.join(tmpRoot, "defPath-infer-"));
    const probe = path.join(dir, "Probe.lean");
    const marker = `__DEFPATH_INFER_${process.pid}_${Date.now()}_`;
    const chunks = [source.endsWith("\n") ? source : `${source}\n`];
    missing.forEach((name, index) => {
      chunks.push(`#eval IO.println "${marker}${index}_START"`);
      chunks.push(`#check _root_.${name}`);
      chunks.push(`#eval IO.println "${marker}${index}_END"`);
    });
    try {
      fs.writeFileSync(probe, chunks.join("\n"), "utf8");
      const ran = spawnSync("lake", ["env", "lean", "-j", "2", probe], {
        cwd: REPO_ROOT,
        env: { ...leanEnvironment(), LEAN_NUM_THREADS: '2' },
        encoding: "utf8",
        maxBuffer: 64 * 1024 * 1024,
      });
      const segments = new Map();
      const startRe = new RegExp(`^${marker}(\\d+)_START$`);
      const endRe = new RegExp(`^${marker}(\\d+)_END$`);
      let current = null;
      for (const line of String(ran.stdout || "").split(/\r?\n/)) {
        const start = line.match(startRe);
        if (start) {
          current = { index: Number(start[1]), lines: [] };
          continue;
        }
        const end = line.match(endRe);
        if (end && current && Number(end[1]) === current.index) {
          segments.set(current.index, current.lines.join("\n"));
          current = null;
          continue;
        }
        if (current) current.lines.push(line);
      }
      missing.forEach((name, index) => {
        const text = segments.get(index);
        cache.set(name, text == null ? null : returnNodeFromCheck(name, text));
      });
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  }
  for (const name of names) results.set(name, cache.get(name));
  return results;
}

function localDependencies(root, module) {
  if (/^(Lean|Mathlib)(\.|$)/.test(module)) return [];
  try {
    const text = fs.readFileSync(path.join(root, module.replaceAll(".", "/") + ".lean"), "utf8");
    return moduleHeader(text).imports.map(e => e.module);
  } catch (error) {
    if (error.code === "ENOENT") return [];
    throw error;
  }
}

export function moduleDependsOn(moduleName, targetModule, root = REPO_ROOT) {
  const seen = new Set();
  const pending = [moduleName];
  while (pending.length) {
    const module = pending.pop();
    if (module === targetModule) return true;
    if (seen.has(module)) continue;
    seen.add(module);
    pending.push(...localDependencies(root, module));
  }
  return false;
}

// defMove must omit imports that lead back to its destination. Only split
// for a directly imported provider of a call in this abbrev's body.
function needsDownstreamProvider(root, target, text, node, signature, namespace) {
  const body = node.args.find(a => cls(a) === "LeanAssign")?.rhs;
  if (!body) return false;
  const bound = new Set(boundVarNames(signature));
  const calls = new Set();
  for (const term of body.traverse()) {
    if (cls(term) !== "LeanArgsSpaceSeparated") continue;
    const head = term.args[0];
    if (cls(head) === "LeanToken" && !bound.has(head.text))
      calls.add([namespace, head.text].filter(Boolean).join("."));
    if (cls(head) === "LeanProperty") calls.add(nameText(head));
  }
  if (!calls.size) return false;
  for (const {module} of moduleHeader(text).imports) {
    if (!/^(?:Abbrev|Def)\./.test(module) || module === target) continue;
    const file = path.join(root, module.replaceAll(".", "/") + ".lean");
    if (!fs.existsSync(file)) continue;
    const provider = fs.readFileSync(file, "utf8");
    if (![...calls].some(call => provider.includes(call.split(".").at(-1)))) continue;
    let used = false;
    walkModule(compileForDefPath(provider), (decl, enclosing) => {
      const id = defSignature(decl)?.name;
      if (id && calls.has([...enclosing,id].join("."))) used = true;
    });
    if (used && moduleDependsOn(module, target, root)) return true;
  }
  return false;
}

function cycleSafePath(expected, actual, name, root, text, node, signature, namespace) {
  if (!expected?.startsWith("Abbrev/") || expected === actual || !actual.startsWith("Abbrev/")) return expected;
  const leaf = name.split(".").at(-1);
  if (!/^[\p{L}][\p{L}\p{N}_']*$/u.test(leaf)) return expected;
  const asModule = file => file.slice(0, -5).replaceAll("/", ".");
  const source = asModule(actual);
  // The first leaf may itself contain a downstream declaration of the
  // same name (Chapter6.Sequence.IsCauchy vs Chapter5.Sequence.IsCauchy).
  // Recheck each occupied candidate, stopping at the current module so
  // that moving an upstream declaration never displaces its namesake.
  const qualifiers = namespace.split(".").filter(part =>
    part !== expected.split("/")[1] && /^[\p{L}][\p{L}\p{N}_']*$/u.test(part));
  const components = [leaf, ...qualifiers.reverse()];
  while (expected !== actual && fs.existsSync(path.join(root, expected))) {
    const target = asModule(expected);
    const indirect = localDependencies(root, target)
      .some(m => m !== source && moduleDependsOn(m, source, root));
    if (!indirect && !needsDownstreamProvider(root, target, text, node, signature, namespace)) break;
    expected = expected.slice(0, -5) + "/" + (components.shift() ?? leaf) + ".lean";
  }
  return expected;
}

/**
 * Every `def`, `abbrev`, or `theorem` of a Lean file with its prescribed and actual path.
 *
 * @param {string} filePath
 * @param {{ source?: string, ast?: object, firstDefOnly?: boolean, def?: string, root?: string, skipLean?: boolean }} [options]
 * @returns {{ defs: object[], ok: boolean, warnings?: string[] }}
 */
export function defPaths(filePath, options = {}) {
  const abs = path.resolve(filePath);
  const source = options.source != null
    ? String(options.source)
    : fs.readFileSync(abs, "utf8");
  const ast = options.ast ?? compileForDefPath(source);
  const actual = path.relative(options.root || REPO_ROOT, abs).replace(/\\/g, "/");
  const entries = [];
  let firstDefSeen = false;
  const singleDefNamespaces = walkModule(ast, (node, enclosing, leanOpen) => {
    if (options.theoremOnly && cls(node) !== "LeanTheorem") return;
    if (options.firstDefOnly) {
      if (firstDefSeen || cls(node) !== "LeanDef") return;
      firstDefSeen = true;
    }
    const signature = defSignature(node);
    if (!signature || !signature.name) return;
    const fullName = [...enclosing, signature.name].filter(Boolean).join(".");
    if (options.def && options.def !== fullName && options.def !== signature.name) return;
    const namespace = fullName.split(".").slice(0, -1).join(".");
    const isTheorem = cls(node) === "LeanTheorem";
    // Unlike `def`, a theorem path starts with its class type and has no
    // meaningful root-namespace fallback. Fail instead of silently dropping
    // the empty namespace component and suggesting a bogus path.
    if (!namespace && isTheorem && !options.theoremOnly) {
      const declarationLine = node.firstToken?.()?.line ?? node.line;
      throw new Error(
        `theorem ${signature.name} must be declared inside a namespace (${actual}:${declarationLine})`,
      );
    }
    const warnings = [...matrixNotationWarnings(signature), ...laurentNotationWarnings(node)];
    // Inspect only the written result, before any inferred types are filled in.
    let result = ungroup(signature.writtenResult);
    const implicit = [];
    while (isArrow(result)) {
      const [binder, rest] = result.args;
      if (cls(binder) !== "LeanBrace" || !bindersOf(binder)?.length) break;
      implicit.push(binder);
      result = ungroup(rest);
    }
    if (implicit.length) warnings.push(
      `warning:${implicit[0].line ?? node.line}: [implicit-result-binder] Move \`${implicit.join(" ")}\` before the declaration colon because it affects the canonical path. Recursive equations may need adjustment.`
    );
    const exactWarning = defBodyExactWarning(node);
    if (exactWarning) warnings.push(`warning:${exactWarning.line}: ${exactWarning.info}`);
    entries.push({ node, signature, fullName, namespace, isTheorem, warnings, leanOpen });
  });
  for (const entry of entries) {
    const block = singleDefNamespaces.get(entry.node);
    if (!block) continue;
    entry.warnings.push(
      `warning:${block.line}: [single-def-namespace] namespace \`${block.name}\` contains only a single def: write the fully qualified declaration \`def ${entry.fullName} …\` and remove \`namespace ${block.name}\` / \`end ${block.name}\``,
    );
  }
  const missingReturns = entries.filter((entry) => !entry.signature.returnNode);
  // `skipLean` is the AST-only mode for tooling/tests: omit return annotations
  // instead of spawning `lake env lean`; classification still runs on source.
  if (missingReturns.length && !options.skipLean) {
    const inferred = inferReturnNodes(source, missingReturns.map((entry) => entry.fullName));
    for (const entry of missingReturns) {
      const returnNode = inferred.get(entry.fullName);
      if (returnNode) entry.signature.returnNode = returnNode;
    }
  }
  const defs = entries.map(({ node, signature, fullName, namespace, isTheorem, warnings, leanOpen }) => {
    const suggestion = suggestedDefPath(namespace, signature, cls(node));
    const inferable = cls(node) === "LeanDef" && inferableInputWarnings(signature, warnings);
    const receiverWarning = receiverNamespaceWarning(node, fullName, signature, suggestion, leanOpen, inferable);
    if (receiverWarning) warnings.push(receiverWarning);
    const expected = cycleSafePath(suggestion?.path ?? null, actual, fullName, options.root || REPO_ROOT,
      source, node, signature, namespace);
    return {
      name: fullName,
      ...declarationWarnings(node, signature.name, warnings),
      line: node.line,
      namespace,
      classType: suggestion?.classType ?? null,
      returnType: signature.returnNode
        ? classNameOfType(signature.returnNode, boundVarNames(signature))
        : null,
      expected,
      actual,
      ok: !!expected && expected === actual,
    };
  });
  // Report file commands once, even when several declarations share them.
  const warnings = [];
  if (/^(?:variables?|universe)\b/m.test(source)) {
    const lines = blankLeanComments(source).split(/\r?\n/);
    for (const [i, line] of lines.entries()) {
      const kind = binderCommand(line);
      if (!kind) continue;
      const advice = kind === "universe"
        ? "declare universe parameters on the declaration"
        : "write the binders directly in the declaration signature";
      warnings.push(`warning:${i + 1}: [def-binder-command] \`${line.trim()}\`: ${advice}`);
    }
  }
  return { defs, ok: defs.every((def) => def.ok), ...(warnings.length ? { warnings } : {}) };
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
      if (arg === "--json" || arg === "--table" || arg === "--skip-lean") {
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
        "Usage: node scripts/defPath.js [--json|--table] [--def <name>] [--skip-lean] <file.lean>",
      );
    }
    const result = defPaths(file, {
      def: options.get("--def"),
      skipLean: options.has("--skip-lean"),
    });
    const { defs, ok } = result;
    if (!options.has("--json")) {
      for (const warning of result.warnings || []) console.warn(warning);
      for (const def of defs) for (const warning of def.warnings || []) console.warn(warning);
    }
    if (options.has("--json")) console.log(JSON.stringify(result, null, 2));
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
