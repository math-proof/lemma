/**
 * Canonical module path of a Lean `instance`.
 *
 * Unlike `defPath.js`, instances are not classified by their explicit value
 * arguments. An instance is identified by the typeclass it implements and the
 * arguments of that return type:
 *
 *   Instance/<Class>/<Arg0Type>/<Arg1Type>/….lean
 *
 * The return-type arguments stay in source order. Square-bracket premises
 * (`[Mul α]`, `[Zero α]`, `[Exp α]`) are not path components. Implicit `{α}`
 * and explicit `(x : T)` binders are not path components either, because they
 * normally occur in the return type already.
 * Function/proof terms used as class arguments are reduced to their structural
 * token (`fun _ i => i < n` → `Fun_Lt`); tactic proofs (`by …`) are omitted.
 *
 * Example:
 *   instance [Exp α] : Exp (Tensor α s)
 *     → Instance/Exp/Tensor/Exp.lean
 *
 * The optional instance name (often `instFoo`) is not part of the path, so
 * anonymous and named instances with the same type classify identically.
 *
 * Usage:
 *   node scripts/instancePath.js [--json|--table] [--instance <name>] <file.lean>
 *
 * `--disambiguate` adds a namespace/name-qualified `--to` candidate for a
 * pending instance whose plain canonical target is already occupied; the
 * default `expected` path is never changed by repository state.
 */
import fs from "node:fs";
import { declarationWarnings } from "./lint/declarationAttribute.js";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { REPO_ROOT } from "../server/lean/modulePath.js";
import { cls } from "./lemmaSection.js";
import {
  classNameOfType,
  receiverAwareTypeToken,
  compileForDefPath,
  laurentNotationWarnings,
  matrixNotationWarnings,
  namespaceName,
  unwrappedCommand,
} from "./defPath.js";

const ROOT = "Instance";
const IGNORED = new Set(["LeanLineComment", "LeanBlockComment", "LeanCaret"]);

/** Type-notation symbols that can survive structural tokenization. */
const PATH_SYMBOLS = [
  ["↥", "Subtype"],
  ["≃", "Equiv"],
  ["≅", "Iso"],
  ["×", "Times"],
  ["⊕", "DirectSum"],
  ["⊗", "Tensor"],
  ["∑", "Sum"],
  ["∏", "Prod"],
  ["∫", "Integral"],
];

/**
 * Notation glyphs that are Unicode letters (so they pass VALID_PATH_COMPONENT)
 * but are not Lean identifier characters. `ᘁP` denotes the left dual of `P`
 * (see `Instance/HasDualProjectiveProperty/Type.lean`), yet Lake rejects
 * `Instance/Projective/ᘁP` as a module name.
 */
const PATH_GLYPHS = [
  ["ᘁ", "LeftDual"],
  // Postfix `ᵐᵒᵖ` (MulOpposite) is three modifier letters, hence a valid
  // Unicode path component but not a Lean identifier: `GrRingOf/ᵐᵒᵖ` fails
  // as a Lake module, while their semantic spelling is `Op`.
  ["ᵐᵒᵖ", "Op"],
  // Longest glyph first: a lone `ᵐ` (left module action, `X ◁ᵐ f`) is also
  // a modifier letter, so `Instance/IsIso/ᵐ` is not a Lake module.
  ["ᵐ", "LeftModAct"],
  // Greek capitals `Π`/`Σ` are `\p{L}` but Lean's lexer rejects them as
  // identifier characters: `Instance.Epi.FΠ` parses as `Instance.Epi.F`.
  // `Πʳ` is the restricted-product notation (its `ʳ` modifier letter is also
  // rejected), so longest first.
  ["Πʳ", "PiRestricted"],
  ["Π", "Pi"],
  ["Σ", "Sigma"],
];

const VALID_PATH_COMPONENT = /^[\p{L}_][\p{L}\p{N}_'!?]*$/u;

/**
 * Mathematical alphanumeric digits (U+1D7CE…U+1D7FF, five 10-digit blocks:
 * bold, double-struck, sans-serif, sans-serif bold, monospace). Lean treats
 * them as notation, not identifier characters: `Instance.Additive𝟭` is not a
 * Lake module and its import parses as `Instance.Additive`.
 */
const MATH_DIGIT = /[\u{1D7CE}-\u{1D7FF}]/gu;
const MATH_DIGIT_WORDS = [
  "Zero", "One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine",
];

/** A Lake/Lean module component: transliterate notation and strip anything else. */
export function pathComponent(value) {
  let text = String(value ?? "");
  for (const [glyph, word] of PATH_GLYPHS) text = text.split(glyph).join(word);
  text = text.replace(MATH_DIGIT, (ch) =>
    MATH_DIGIT_WORDS[(ch.codePointAt(0) - 0x1D7CE) % 10]);
  if (VALID_PATH_COMPONENT.test(text)) return text;
  for (const [symbol, word] of PATH_SYMBOLS) text = text.split(symbol).join(word);
  text = text.replace(/[^\p{L}\p{N}_'!?]+/gu, "_").replace(/^_+|_+$/g, "");
  if (!text) return "Type";
  if (!/^[\p{L}_]/u.test(text)) text = "T" + text;
  return text;
}

function meaningful(nodes) {
  return (nodes || []).filter((node) => node && !IGNORED.has(cls(node)));
}

function firstMeaningful(nodes) {
  return meaningful(nodes)[0] || null;
}

function isGroup(node) {
  const c = cls(node);
  return c === "LeanArgsSpaceSeparated" || c === "LeanArgsNewLineSeparated" ||
    c === "LeanArgsIndented" || c === "LeanStatements";
}

function unwrapSingleton(node) {
  let n = node;
  for (;;) {
    const c = cls(n);
    if (c === "LeanParenthesis" || c === "LeanBrace" || c === "LeanBracket") {
      const children = meaningful(n.args);
      if (children.length === 1) {
        n = children[0];
        continue;
      }
    }
    if (isGroup(n)) {
      const children = meaningful(n.args);
      if (children.length === 1) {
        n = children[0];
        continue;
      }
    }
    break;
  }
  return n;
}

/** `(priority := low)` and similar modifiers sit in front of the instance name. */
function isInstanceModifier(node) {
  if (cls(node) !== "LeanParenthesis") return false;
  const inner = unwrapSingleton(firstMeaningful(node.args));
  if (cls(inner) !== "LeanAssign") return false;
  const lhs = inner.args?.[0];
  return cls(lhs) === "LeanToken" && /^(priority|local|scoped)$/.test(lhs.text || "");
}

function nameText(node) {
  if (!node) return "";
  if (cls(node) === "LeanToken") return node.text || "";
  if (cls(node) === "LeanProperty" || cls(node) === "LeanGet") {
    return (node.args || []).map(nameText).filter(Boolean).join(".");
  }
  return String(node).trim().split(/\s+/)[0] || "";
}

/** The signature colon is the shallowest colon: binder colons live below it. */
function findSignatureColon(node) {
  let best = null;
  let bestDepth = Infinity;
  function visit(current, depth) {
    if (!current || typeof current !== "object" || depth > bestDepth) return;
    if (cls(current) === "LeanColon") {
      best = current;
      bestDepth = depth;
      return; // nested colons can only be binder/type annotations
    }
    for (const child of current.args || []) visit(child, depth + 1);
  }
  visit(node, 0);
  return best;
}

/** True for a group containing only binder groups (possibly nested lines). */
function isBinderSequence(node) {
  if (binderOf(node)) return true;
  if (!isGroup(node)) return false;
  const children = meaningful(node.args);
  return children.length > 0 && children.every(isBinderSequence);
}

/**
 * One binder group. Square brackets are instance premises even when anonymous
 * (`[Exp α]` has no colon); parentheses/braces require `name : type`.
 */
function binderOf(node) {
  const c = cls(node);
  if (c !== "LeanParenthesis" && c !== "LeanBrace" && c !== "LeanBracket") return null;
  const inner = unwrapSingleton(firstMeaningful(node.args));
  if (!inner || cls(inner) === "LeanAssign") return null;
  if (cls(inner) === "LeanColon") {
    const [, typeNode] = inner.args || [];
    if (!typeNode) return null;
    return { kind: c === "LeanBracket" ? "instance" : c === "LeanBrace" ? "implicit" : "explicit", typeNode };
  }
  // `[Exp α]`, `[NeZero n]`: the whole group is the premise type.
  if (c === "LeanBracket") {
    return { kind: "instance", typeNode: inner };
  }
  return null;
}

function collectBinders(node, out) {
  if (!node || typeof node !== "object") return out;
  const binder = binderOf(node);
  if (binder) {
    out.push(binder);
    return out;
  }
  if (isGroup(node)) {
    for (const child of meaningful(node.args)) collectBinders(child, out);
  }
  return out;
}

/** Name, binders and return type of a named or anonymous `instance`. */
export function instanceSignature(instanceNode) {
  const colon = findSignatureColon(instanceNode);
  if (!colon) return null;
  let [head, ...restRaw] = colon.args || [];
  let rest = meaningful(restRaw);
  // `:= value` form wraps the signature in a `LeanAssign`: the colon is the
  // first child and the value follows it as a sibling.
  if (cls(head) === "LeanColon") {
    [head, ...restRaw] = head.args || [];
    rest = meaningful(restRaw);
  } else if (cls(head) === "LeanAssign") {
    const nested = meaningful(head.args);
    const colonIndex = nested.findIndex((node) => cls(node) === "LeanColon");
    if (colonIndex >= 0) {
      [head, ...restRaw] = nested[colonIndex].args || [];
      rest = meaningful(restRaw);
    }
  } else if (cls(head) === "LeanArgsIndented" && cls(head.args?.[0]) === "LeanToken") {
    // Named `:=` instances place the whole signature (name + binder groups)
    // inside the colon's first `LeanArgsIndented` child.
    const children = meaningful(head.args);
    const nameIndex = children.findIndex((node) => cls(node) === "LeanToken");
    if (nameIndex >= 0) {
      head = children[nameIndex];
      const trailing = children.slice(nameIndex + 1);
      if (trailing.length) rest = [...trailing, ...rest];
    }
  }

  let name = null;
  const leading = [];
  if (head) {
    if (cls(head) === "LeanToken" || cls(head) === "LeanProperty" || cls(head) === "LeanGet") {
      const text = nameText(head);
      if (/^[\p{L}_][\p{L}\p{N}_'.!?]*$/u.test(text)) name = text;
      else leading.push(head);
    } else     if (isGroup(head)) {
      const children = meaningful(head.args);
      const nameIndex = children.findIndex((node) => {
        if (isInstanceModifier(node)) return false;
        if (cls(node) !== "LeanToken" && cls(node) !== "LeanProperty" && cls(node) !== "LeanGet") return false;
        return /^[\p{L}_][\p{L}\p{N}_'.!?]*$/u.test(nameText(node));
      });
      // The name is the first identifier. A later token is a binder, not the name.
      const beforeBinders = nameIndex >= 0 && children.slice(0, nameIndex).every(isInstanceModifier);
      if (beforeBinders) {
        name = nameText(children[nameIndex]);
        children.splice(nameIndex, 1);
      }
      leading.push(...children);
    } else {
      leading.push(head);
    }
  }

  const binders = [];
  for (const child of leading) collectBinders(child, binders);
  // Everything before the return type is a binder; the first non-binder is the
  // returned typeclass application. `where`/`:={…}` body nodes follow it.
  let returnNode = null;
  for (const child of rest) {
    if (isBinderSequence(child)) {
      collectBinders(child, binders);
      continue;
    }
    returnNode = child;
    break;
  }
  if (!returnNode) return null;
  return { name, binders, returnNode };
}

/** Split `C a b` into its class `C` and argument nodes `[a, b]`. */
function returnApplication(returnNode) {
  const node = unwrapSingleton(returnNode);
  if (!node) return { className: "", args: [] };
  if (cls(node) === "LeanToken" || cls(node) === "LeanProperty" || cls(node) === "LeanGet") {
    return { className: classNameOfType(node), args: [] };
  }
  if (!isGroup(node)) {
    return { className: classNameOfType(node), args: [] };
  }
  const children = meaningful(node.args);
  if (!children.length) return { className: "", args: [] };
  return {
    className: classNameOfType(children[0]),
    args: children.slice(1),
  };
}

/** Tactic proof terms are values, not identifying type parameters. */
function isNonIdentifyingArgument(node) {
  return cls(unwrapSingleton(node)) === "Lean_by";
}

/**
 * @param {string} namespace enclosing namespace (currently informational)
 * @param {object} signature result of `instanceSignature`
 * @returns {{path:string,components:string[],className:string,arguments:string[],premises:string[]}|null}
 */
export function suggestedInstancePath(namespace, signature) {
  if (!signature?.returnNode) return null;
  const { className, args } = returnApplication(signature.returnNode);
  if (!className) return null;

  const argumentTokens = args
    .filter((arg) => !isNonIdentifyingArgument(arg))
    // `receiverAwareTypeToken` uses the structural fingerprint for non-type nodes:
    // `fun _ i => i < n` → `Fun_Lt`, `Fin n → α` → `FunctionFin`, and keeps the
    // receiver of a bare-identifier projection (`dualLattice.Adj` → `AdjDualLattice`).
    .map((arg) => receiverAwareTypeToken(arg))
    .filter(Boolean);
  const premises = signature.binders
    .filter((binder) => binder.kind === "instance")
    // Only the outer class identifies the premise: `[Module ℝ E]` → `Module`,
    // not `ModuleReal` / `ModuleRealE`.
    .map((binder) => returnApplication(binder.typeNode).className || classNameOfType(binder.typeNode))
    .filter(Boolean)
    .sort();

  const safeClassName = pathComponent(className);
  const safeArguments = argumentTokens.map(pathComponent);
  const components = [safeClassName, ...safeArguments];
  if (!components.length || components.some((part) => !part)) return null;
  return {
    path: [ROOT, ...components].join("/") + ".lean",
    components,
    className: safeClassName,
    arguments: safeArguments,
    premises,
  };
}

/**
 * Opt-in `--to` candidate for a pending instance whose plain canonical target
 * is already occupied by another module.
 *
 * `expected` stays a pure function of the declaration's syntax on purpose: the
 * classifier groups different full types with the same coarse argument token
 * (`Brace`, `Fiber`, …), and that grouping is what puts similar instances in
 * one canonical file. If occupation itself changed `expected`, every pending
 * instance hitting an occupied target would be split instead of merged, and
 * `expected` would depend on which files happen to exist in the checkout.
 *
 * The qualifier is taken from the declaration itself (last namespace segment,
 * then its name), so the candidate is stable and reproducible.
 */
export function disambiguatedInstancePath(info, options = {}) {
  const root = options.root || REPO_ROOT;
  if (!info?.expected || info.expected === info.actual) return null;
  if (!fs.existsSync(path.join(root, info.expected))) return null;
  const [head, ...components] = info.expected.replace(/\.lean$/, "").split("/");
  if (head !== ROOT || !components.length) return null;
  const segments = String(info.namespace || "").split(".").filter(Boolean);
  const shortName = String(info.name || "").split(".").at(-1) || "";
  const qualifier = segments.length ? pathComponent(segments.at(-1)) : "";
  const name = shortName
    ? pathComponent(shortName.charAt(0).toUpperCase() + shortName.slice(1))
    : "";
  const [className, ...args] = components;
  const candidates = [qualifier || name, qualifier && name ? qualifier + name : "", name]
    .filter(Boolean)
    .map((candidate) => [head, className, candidate, ...args].join("/") + ".lean");
  // A file already migrated to a qualified target is its own answer.
  if (candidates.includes(info.actual)) return info.actual;
  return candidates.find((target) => !fs.existsSync(path.join(root, target))) ?? null;
}

function walkModule(ast, visit) {
  const stack = [];
  for (const node of ast.args || []) {
    const c = cls(node);
    if (c === "LeanNamespace") {
      stack.push(namespaceName(node));
    } else if (c === "LeanSection") {
      stack.push("");
    } else if (c === "LeanEnd") {
      stack.pop();
    } else {
      const declaration = unwrappedCommand(node);
      if (cls(declaration) === "LeanInstance") visit(declaration, stack.filter(Boolean));
    }
  }
}

const ALIAS_DECL = /^\s*(?:(?:public|private|protected|local|scoped|noncomputable|unsafe|partial|nonrec)\s+)*alias\b/;

/** Mask `alias` declarations, including indented continuation lines, without moving lines. */
function maskAliasDeclarations(source) {
  const lines = source.split("\n");
  const indentation = (line) => (String(line ?? "").match(/^[ \t]*/) ?? [""])[0].length;
  let changed = false;
  for (let i = 0; i < lines.length; i++) {
    if (!ALIAS_DECL.test(lines[i])) continue;
    changed = true;
    const indent = indentation(lines[i]);
    lines[i] = "";
    let j = i + 1;
    while (j < lines.length) {
      if (lines[j].trim() === "") {
        let next = j + 1;
        while (next < lines.length && lines[next].trim() === "") next++;
        if (next >= lines.length || indentation(lines[next]) <= indent) break;
        j = next;
        continue;
      }
      if (indentation(lines[j]) <= indent) break;
      lines[j] = "";
      j++;
    }
    i = j - 1;
  }
  return changed ? lines.join("\n") : source;
}

/**
 * Parse with positions intact. The original source is preferred: blanking a
 * modifier that the parser already accepts can change its command shape.
 * Masking is only a fallback for unsupported instance modifiers and `alias`
 * declarations. Alias lines are cleared in place; instance modifiers are
 * removed rather than blanked so `instance` starts at the line's original
 * indentation (padding it with spaces makes the command look indented and
 * detaches its binders and return type into sibling nodes).
 */
export function compileInstanceSource(source) {
  try {
    return compileForDefPath(source);
  } catch (originalError) {
    const masked = maskAliasDeclarations(source).replace(
      /^([ \t]*)(?:(?:public|private|protected|unsafe|partial|nonrec|noncomputable|local|scoped)[ \t]+)+(?=instance\b)/gm,
      "$1",
    );
    if (masked === source) throw originalError;
    try {
      return compileForDefPath(masked);
    } catch {
      throw originalError;
    }
  }
}

/**
 * Every instance in a file with its prescribed and actual path.
 * Unclassifiable instances are returned with `expected: null` so an audit can
 * count parser/coverage gaps instead of silently dropping them.
 */
export function instancePaths(filePath, options = {}) {
  const abs = path.resolve(filePath);
  const source = options.source != null ? String(options.source) : fs.readFileSync(abs, "utf8");
  const ast = compileInstanceSource(source);
  const actual = path.relative(options.root || REPO_ROOT, abs).replace(/\\/g, "/");
  const instances = [];
  walkModule(ast, (node, enclosing) => {
    const signature = instanceSignature(node);
    const shortName = signature?.name || null;
    const fullName = shortName ? [...enclosing, shortName].join(".") : null;
    if (options.instance && options.instance !== fullName && options.instance !== shortName) return;
    const suggestion = suggestedInstancePath(enclosing.join("."), signature);
    let expected = suggestion?.path || null;
    const warnings = [
      ...(signature ? matrixNotationWarnings(signature) : []),
      ...laurentNotationWarnings(node),
    ];
    // A namespace-qualified canonical file is canonical once its plain target
    // is occupied: `expected` then follows the file the instance actually
    // lives in, so `--json` verification agrees with an explicit `--to` move.
    const disambiguated = disambiguatedInstancePath(
      { expected, actual, namespace: enclosing.join("."), name: fullName }, options);
    if (disambiguated && disambiguated === actual) expected = disambiguated;
    instances.push({
      name: fullName,
      ...declarationWarnings(node, shortName, warnings),
      anonymous: !shortName,
      line: node.line,
      namespace: enclosing.join("."),
      className: suggestion?.className || null,
      arguments: suggestion?.arguments || [],
      premises: suggestion?.premises || [],
      expected,
      actual,
      ok: !!expected && expected === actual,
      ...(options.disambiguate ? { disambiguated } : {}),
    });
  });
  return { instances, ok: instances.every((instance) => instance.ok) };
}

/** Prescribed path for one declaration (by full or short name). */
export function instancePath(filePath, instanceName, options = {}) {
  const { instances } = instancePaths(filePath, { ...options, instance: instanceName });
  if (!instances.length) throw new Error(`No instance named ${instanceName} in ${filePath}`);
  return instances[0];
}

function label(instance) {
  return instance.name || `(anonymous@${instance.line})`;
}

function renderTable(instances) {
  const cell = (value) => String(value ?? "—").replace(/\|/g, "\\|").replace(/[\r\n]+/g, " ");
  return [
    "| instance | class | arguments | premises | expected | actual | verdict |",
    "| --- | --- | --- | --- | --- | --- | --- |",
    ...instances.map((instance) => `| ${cell(label(instance))} | ${cell(instance.className)} | ` +
      `${cell(instance.arguments.join(", "))} | ${cell(instance.premises.join(", "))} | ` +
      `${cell(instance.expected)} | ${cell(instance.actual)} | ${instance.ok ? "√" : "×"} |`),
  ].join("\n");
}

function renderLines(instances) {
  return instances.map((instance) => {
    const hint = instance.disambiguated
      ? `  (--to ${instance.disambiguated.replace(/\.lean$/, "").replaceAll("/", ".")})`
      : "";
    if (instance.ok) return `√ ${label(instance)} -> ${instance.expected}${hint}`;
    return `× ${label(instance)} -> ${instance.expected || "(could not classify)"}  (actual: ${instance.actual})${hint}`;
  }).join("\n");
}

function cli() {
  const options = new Map();
  let file;
  const argv = process.argv.slice(2);
  try {
    for (let i = 0; i < argv.length; i++) {
      const arg = argv[i];
      if (arg === "--json" || arg === "--table" || arg === "--disambiguate") {
        options.set(arg, true);
      } else if (arg === "--instance") {
        const value = argv[++i];
        if (!value || value.startsWith("-")) throw new Error("--instance requires a value");
        options.set("--instance", value);
      } else if (arg.startsWith("-") || file) {
        throw new Error(`Unexpected argument: ${arg}`);
      } else {
        file = arg;
      }
    }
    if (!file) {
      throw new Error("Usage: node scripts/instancePath.js [--json|--table|--disambiguate] [--instance <name>] <file.lean>");
    }
    const report = instancePaths(file, {
      instance: options.get("--instance"),
      disambiguate: options.has("--disambiguate"),
    });
    if (!options.has("--json")) {
      for (const instance of report.instances)
        for (const warning of instance.warnings ?? []) console.warn(warning);
    }
    if (options.has("--json")) console.log(JSON.stringify(report, null, 2));
    else if (options.has("--table")) console.log(renderTable(report.instances));
    else console.log(renderLines(report.instances));
    if (!report.ok) process.exitCode = 1;
  } catch (error) {
    console.error(error.message || error);
    process.exitCode = 1;
  }
}

const isMain = process.argv[1] &&
  pathToFileURL(path.resolve(process.argv[1])).href === import.meta.url;

if (isMain) cli();
