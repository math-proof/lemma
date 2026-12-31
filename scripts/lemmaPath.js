import fs from "fs";
import { declarationWarnings, printPathWarnings } from "./lint/declarationAttribute.js";
import path from "path";
import { pathToFileURL } from "url";
import { compile } from "../server/parser/lean.js";
import { Lean } from "../server/parser/lean/base.js";
import { json2pathPatterns, json2regex, regex2dag, dag2suggession, suggestionMatches } from "../server/parser/lean/json2regex.js";
import {
  TYPE_TO_SECTION,
  DATA_TYPE_SECTIONS,
  LEMMA_ROOT,
  pickSection,
  existingSections,
  nonDataFolder,
  customSection,
  importSections,
  openDataSections,
  refusedSectionFolder,
  sectionKindMap,
  cls,
  unwrapParen,
  firstConclusion,
  conclusionNode,
  reassociateDotProduct,
} from "./lemmaSection.js";
import { collapseEqSelf } from "../server/lean/modulePath.js";

// Syntax.Analysis.Real.Limits uses literal 0 and ∞ after the arrow.
// The parser groups ¬a → 0 as (¬a) → 0, but Lean negates the predicate.
function limitPredicate(node) {
  let arrow = unwrapParen(node);
  const outerNot = cls(arrow) === "Lean_lnot";
  if (outerNot) arrow = unwrapParen(arrow.args[0]);
  if (cls(arrow) !== "Lean_rightarrow") return null;
  const [lhs, rhs] = arrow.args;
  if (cls(rhs) !== "LeanToken" || !["0", "∞"].includes(rhs.text)) return null;
  const predicate = rhs.text === "∞" ? "Infinite" : "Infinitesimal";
  const innerNot = cls(lhs) === "Lean_lnot";
  return { predicate, operand: innerNot ? lhs.args[0] : lhs, outerNot, innerNot };
}

function isPropHyp(typeNode) {
  if (!typeNode) return false;
  if (indepAtom(typeNode)) return true;
  if (cls(unwrapParen(typeNode)) === "LeanDistributed") return true;
  const name = cls(typeNode);
  if (["Lean_forall","Lean_exists","Lean_lt","Lean_gt","Lean_le","Lean_ge","LeanEq","Lean_ne","LeanNe","Lean_leftrightarrow","Lean_land","Lean_lor","Lean_lnot","Lean_in","LeanIn","Lean_notin","Lean_subseteq","LeanDvd","LeanDistributed"].includes(name)) return true;
  if (name === "Lean_rightarrow") {
    const args = typeNode.args || [];
    return !!limitPredicate(typeNode) || isPropHyp(args[0]) || isPropHyp(args[1]);
  }
  if (name === "LeanArgsSpaceSeparated") {
    let head = typeNode.args?.[0];
    if (cls(head) === "LeanProperty" && cls(head.args?.[1]) === "LeanToken" && /^[A-Z][A-Za-z0-9]+$/.test(head.args[1].text || "") && !TYPE_TO_SECTION[head.args[1].text]) return true;
    if (cls(head) === "LeanGet" && cls(head.args?.[0]) === "LeanToken") head = head.args[0];

    if (cls(head) === "LeanToken") {
      const t = head.text;
      if (t === "Pairwise" || t === "And" || t === "Or" || t === "Not" || /^Is[A-Z]/.test(t) || /^Has[A-Z]/.test(t)) return true;
      const dataHeads = new Set([
        "Matrix", "Set", "Finset", "List", "Array", "Vector", "Tensor", "Option", "Subtype",
        "Type", "Sort", "Nat", "Int", "Rat", "Real", "Complex", "Fin", "Bool", "String", "Unit",
      ]);
      if (t && /^[A-Z][A-Za-z0-9]+$/.test(t) && t.length >= 3 && !dataHeads.has(t)) return true;
    }
  }
  if (name === "LeanProperty") return true;
  if (name === "LeanParenthesis") return isPropHyp(typeNode.args?.[0]);
  if (name === "LeanStatements") {
    const expr = (typeNode.args || []).find((a) => cls(a) !== "LeanLineComment");
    return isPropHyp(expr);
  }
  return false;
}

function validModuleComponentBasic(c) {
  return /^[\p{L}_][\p{L}\p{N}_'!?\u2080-\u209C\u1D62-\u1D6A\u2070-\u207F]*$/u.test(c || "");
}

function stripIndepWrap(n) {
  let u = unwrapParen(n);
  while ((cls(u) === "LeanArgsNewLineSeparated" || cls(u) === "LeanStatements") && (u.args || []).filter((a) => cls(a) !== "LeanLineComment").length === 1) {
    u = unwrapParen((u.args || []).find((a) => cls(a) !== "LeanLineComment"));
  }
  return u;
}

function indepAtom(node) {
  const u = stripIndepWrap(node);
  if (cls(u) === "Lean_perp") return u.pathToken;
  if (cls(u) === "LeanCond" && cls(stripIndepWrap(u.args?.[0])) === "Lean_perp") return "CondIndep";
  return "";
}

function splitTopConjunction(node, flattenRight = false) {
  let n = node;
  while (n && (cls(n) === "LeanParenthesis" || cls(n) === "LeanStatements" || cls(n) === "LeanArgsNewLineSeparated")) {
    n = cls(n) === "LeanParenthesis" ? n.args?.[0] : firstConclusion(n);
  }
  if (!n || cls(n) !== "Lean_land") return null;
  const [left, right] = n.args || [];
  if (!left || !right) return null;
  const leftParts = splitTopConjunction(left, flattenRight);
  if (!flattenRight) return [...(leftParts || [left]), right];
  const rightParts = splitTopConjunction(right, flattenRight);
  return [...(leftParts || [left]), ...(rightParts || [right])];
}

function hasPathAttr(lemma) {
  return (lemma.args || []).some((a) => {
    if (cls(a) !== "LeanDecorator") return false;
    const walk = (n) => {
      if (!n || typeof n !== "object") return false;
      if (cls(n) === "LeanToken" && n.text === "path") return true;
      return Array.isArray(n.args) && n.args.some(walk);
    };
    return walk(a);
  });
}

function extractLemmas(ast) { return (ast.args || []).filter((a) => cls(a) === "LeanLemma" || cls(a) === "LeanTheorem"); }

function getLemmaName(lemma) {
  const assign = (lemma.args || []).find((a) => cls(a) === "LeanAssign");
  const colon = assign?.args?.find((a) => cls(a) === "LeanColon");
  const argsNode = colon?.args?.find((a) => cls(a) === "LeanArgsIndented" || cls(a) === "LeanArgsSpaceSeparated");
  const nameToken = argsNode?.args?.find((a) => cls(a) === "LeanToken");
  return nameToken?.text || "";
}

function extractLemma(ast, lemmaName) {
  return selectLemma(ast, lemmaName).lemma;
}

// Match Name.constructor_order on the selected declaration's docstring.
function constructorOrder(ast, lemma) {
  let i = ast.args.indexOf(lemma) - 1;
  while (i >= 0 && ["LeanCaret", "LeanLineComment", "LeanBlockComment"].includes(cls(ast.args[i]))) i--;
  const doc = ast.args[i];
  return cls(doc) === "LeanDocString" && String(doc).includes("constructor order");
}

/**
 * The declaration the conclusion fingerprint is taken from, and its zero-based
 * position among the file's `lemma` / `theorem` declarations: the first
 * declaration carrying `@[path]` wins, otherwise the first one. That position is
 * `inverted.lemma_id` — `main` is not necessarily declaration 0.
 */
function selectLemma(ast, lemmaName, lemmaId) {
  const lemmas = extractLemmas(ast);
  const index = Number(lemmaId);
  if (Number.isInteger(index) && index >= 0 && lemmas[index])
    return { lemma: lemmas[index], index };
  if (lemmaName) {
    const named = lemmas.find((l) => getLemmaName(l) === lemmaName);
    if (named) return { lemma: named, index: lemmas.indexOf(named) };
  }
  const lemma = lemmas.find(hasPathAttr) || lemmas[0];
  return { lemma, index: lemma ? lemmas.indexOf(lemma) : -1 };
}

function findColonDeep(node) {
  if (!node || typeof node !== "object") return null;
  if (cls(node) === "LeanColon") return node;
  if (Array.isArray(node.args)) {
    for (const c of node.args) {
      const r = findColonDeep(c);
      if (r) return r;
    }
  }
  return null;
}

function extractSignature(lemma) {
  const outerAssign = (lemma.args || []).find((a) => cls(a) === "LeanAssign");
  if (!outerAssign) return null;
  let colon = (outerAssign.args || []).find((a) => cls(a) === "LeanColon");
  if (!colon) {
    const wrapped = (outerAssign.args || []).find((a) => cls(a) === "LeanAssign");
    colon = wrapped ? findColonDeep(wrapped) : null;
  }
  if (!colon) return null;
  const indented = (colon.args || []).find((a) => cls(a) === "LeanArgsIndented");
  let implyStmts = (colon.args || []).find((a) => cls(a) === "LeanStatements");
  if (!implyStmts) {
    const bare = (colon.args || []).find((a) => {
      const c = cls(a);
      return c && c !== "LeanArgsIndented" && c !== "LeanArgsSpaceSeparated" && c !== "LeanLineComment";
    });
    if (bare) implyStmts = bare;
  }
  return { colon, indented, implyStmts };
}

function extractGivens(sig) {
  // Inline binders can end with an indented continuation attached to the
  // last binder. Descend through layout only, never into a binder's type.
  const args = [];
  function collect(node) {
    switch (cls(node)) {
      case "LeanArgsSpaceSeparated":
      case "LeanArgsIndented":
      case "LeanArgsNewLineSeparated":
        for (const child of node.args) collect(child);
        break;
      case "LeanParenthesis":
      case "LeanLineComment":
        args.push(node);
    }
  }
  collect(sig.colon.args[0]);
  const isGivenMarker = (a) => cls(a) === "LeanLineComment" && /given/i.test(a.text || "");
  let pastGiven = !args.some(isGivenMarker);
  const hyps = [];
  for (const p of args) {
    if (isGivenMarker(p)) { pastGiven = true; continue; }
    if (!pastGiven || cls(p) !== "LeanParenthesis") continue;
    const colon = p.args?.[0];
    if (cls(colon) !== "LeanColon") continue;
    const [binder, typeNode] = colon.args;
    const prop = isPropHyp(typeNode);
    if (!prop && !expressionRelation(typeNode)) continue;
    const names = cls(binder) === "LeanArgsSpaceSeparated" ? (binder.args || []).map((x) => x.text).filter(Boolean) : [binder?.text || ""];
    hyps.push({ name: binder?.text || names[0] || "", names, typeNode, prop });
  }
  return hyps;
}

function truncateMainProof(source) {
  const at = source.indexOf("@[path]");
  const imply = source.indexOf("-- imply", at < 0 ? 0 : at);
  if (imply < 0) return source;
  const m = /:=(\s|$)/.exec(source.slice(imply));
  if (!m) return source;
  return source.slice(0, imply + m.index) + ":= by\n  sorry\n";
}

function extractPathLemmaSource(source) {
  const at = source.indexOf("@[path]");
  if (at < 0) return null;
  let body = source.slice(at);
  const imply = body.indexOf("-- imply");
  if (imply >= 0) {
    const m = /:=(\s|$)/.exec(body.slice(imply));
    if (m) body = body.slice(0, imply + m.index) + ":= by\n  sorry\n";
  }
  return "import Mathlib\n\n" + body;
}

export function compileLemmaSource(source) {
  const attempts = [source];
  const cut = truncateMainProof(source);
  if (cut !== source) attempts.push(cut);
  const mini = extractPathLemmaSource(source);
  if (mini && !attempts.includes(mini)) attempts.push(mini);
  let lastErr;
  for (const src of attempts) {
    try {
      return compile(src);
    } catch (e) {
      lastErr = e;
    }
  }
  throw lastErr;
}

function stripLeanComments(source) {
  return String(source || "")
    .replace(/\/-([\s\S]*?)-\//g, "\n")
    .replace(/--[^\n]*/g, "");
}

function isDefinitionsDeclHeavy(source) {
  const stripped = stripLeanComments(source);
  const declRe = /(?:^|\n)(?:@[^\n]*\n)*(?:(?:noncomputable|private|protected|scoped|partial|unsafe)\s+)*(?:structure|instance|class)\s+/;
  const capDefRe = /(?:^|\n)(?:@[^\n]*\n)*(?:(?:noncomputable|private|protected|scoped|partial|unsafe)\s+)*def\s+[A-Z]/;
  return declRe.test(stripped) || capDefRe.test(stripped);
}

export function isDefinitionsPackage(source) {
  const stripped = stripLeanComments(source);
  const lemmaRe = /(?:^|\n)(?:@[^\n]*\n)*(?:(?:noncomputable|private|protected|scoped)\s+)*(?:lemma|theorem)\s+/g;
  return [...stripped.matchAll(lemmaRe)].length > 1;
}

function definitionsRenameRefuseReason(source) {
  if (isDefinitionsDeclHeavy(source)) {
    return "Structure/def/instance file - leave in Definitions (not a Lemma/ rename candidate)";
  }
  if (isDefinitionsPackage(source)) {
    return "Multi-decl package - leave in Definitions (carve a single primary lemma first)";
  }
  return null;
}

function readPathSignature(filePath, lemmaName, options) {
  const abs = options.file ? path.resolve(options.file) : path.resolve(filePath);
  const source = options.source != null
    ? String(options.source).replace(/\r\n/g, "\n")
    : fs.readFileSync(abs, "utf8").replace(/\r\n/g, "\n");
  const curTopEarly = path.relative(LEMMA_ROOT, abs).replace(/\\/g, "/").split("/")[0];
  if (curTopEarly === "Definitions") {
    const refuse = definitionsRenameRefuseReason(source);
    if (refuse) throw new Error(refuse);
  }
  const ast = options.ast ?? compileLemmaSource(source);
  const lemma = extractLemma(ast, lemmaName);
  if (!lemma) throw new Error("No LeanLemma found");
  const sig = extractSignature(lemma);
  if (!sig) throw new Error("Could not find lemma signature");
  for (const r of [sig.colon.args[0], sig.implyStmts]) reassociateDotProduct(r);
  const sections = existingSections();
  const curTop = path.relative(LEMMA_ROOT, abs).replace(/\\/g, "/").split("/")[0];
  const dataSections = sections.filter((s) => {
    if (nonDataFolder(s)) return false;
    if (refusedSectionFolder(s)) return sectionKindMap().get(s) === "type class" && s === curTop;
    return true;
  });
  const givens = extractGivens(sig);
  const givenTypeNodes = givens.map((h) => h.typeNode);
  const currentCustom = nonDataFolder(curTop) ? customSection(sections, sig.implyStmts, givenTypeNodes, importSections(source, sections), sig.indented) : null;
  const keepCurrentCustom = !!currentCustom && nonDataFolder(currentCustom) && curTop === currentCustom;
  const custom = keepCurrentCustom ? currentCustom : customSection(dataSections, sig.implyStmts, givenTypeNodes, importSections(source, dataSections), sig.indented);
  const picked = pickSection(sig.colon, keepCurrentCustom ? sections : dataSections, {
    custom,
    file: abs,
    imports: [
      ...[...importSections(source, sections).keys()].filter((s) => DATA_TYPE_SECTIONS.has(s) || TYPE_TO_SECTION[s]),
      ...openDataSections(source),
    ],
  });
  const section = options.section || picked.section;
  if (curTop === "Definitions" && refusedSectionFolder(section) && !(sectionKindMap().get(section) === "type class" && section === curTop)) {
    throw new Error(
      `Topic/unknown or illegal section "${section}" - leave in Definitions (not a Lemma/ rename candidate)`
    );
  }
  return { sig, section, givens, lemma, constructorOrder: constructorOrder(ast, lemma), score: picked.score };
}

/** Classify the signature without building the expression naming DAG. */
export function suggestLemmaSection(filePath, lemmaName, options = {}) {
  const { section, score } = readPathSignature(filePath, lemmaName, options);
  return { section, score };
}


const KNOWN_PROP_TOKENS = new Set(["True", "False"]);
const LOGICAL_CONNECTIVES = new Set([
  "Lean_land",
  "Lean_lor",
  "Lean_leftrightarrow",
  "Lean_lnot",
  "LeanNot",
]);

function baseClassName(node, name) {
  for (let proto = Object.getPrototypeOf(node); proto; proto = Object.getPrototypeOf(proto)) {
    if (proto.constructor?.name === name) return true;
  }
  return false;
}

function isQuantifierNode(node) {
  const c = cls(node);
  return c === "Lean_forall" || c === "Lean_exists" || baseClassName(node, "LeanQuantifier");
}

function meaningfulChildren(node) {
  return (node?.args || []).filter((a) => {
    const c = cls(a);
    return c && c !== "LeanLineComment" && c !== "LeanCaret";
  });
}

function stripExprWrapper(node) {
  let n = node;
  while (n && typeof n === "object") {
    const c = cls(n);
    if (c === "LeanParenthesis" || c === "LeanBrace" || c === "LeanBracket") {
      n = n.arg ?? n.args?.[0];
      continue;
    }
    if (c === "LeanStatements" || c === "LeanArgsNewLineSeparated" || c === "LeanArgsIndented") {
      const meaningful = meaningfulChildren(n);
      if (meaningful.length === 1) {
        n = meaningful[0];
        continue;
      }
    }
    break;
  }
  return n;
}

function predicateTypeArity(typeNode) {
  let n = stripExprWrapper(typeNode);
  let count = 0;
  while (cls(n) === "Lean_rightarrow") {
    if (n.subscript || n.modifier) return 0;
    count++;
    n = stripExprWrapper(n.rhs ?? n.args?.[1]);
  }
  return cls(n) === "LeanToken" && n.text === "Prop" ? count : 0;
}

function collectBinderNames(node, names = []) {
  if (!node || typeof node !== "object") return names;
  const c = cls(node);
  if (c === "LeanToken") {
    if (node.text && node.text !== "_") names.push(node.text);
    return names;
  }
  if (c === "LeanCaret" || c === "LeanLineComment") return names;
  if (c === "LeanParenthesis" || c === "LeanBrace" || c === "LeanBracket") {
    return collectBinderNames(node.arg ?? node.args?.[0], names);
  }
  for (const child of node.args || []) collectBinderNames(child, names);
  return names;
}

function signatureBinderColons(sig) {
  const colons = [];
  const seen = new Set();
  const collectArg = (arg) => {
    if (!arg || typeof arg !== "object" || seen.has(arg)) return;
    const c = cls(arg);
    if (c === "LeanColon") {
      colons.push(arg);
      return;
    }
    if (c === "LeanAssign") {
      const lhs = arg.lhs ?? arg.args?.[0];
      if (cls(lhs) === "LeanColon") colons.push(lhs);
      return;
    }
    if (c === "LeanArgsIndented") {
      seen.add(arg);
      collectArg(arg.rhs ?? arg.args?.[1]);
      return;
    }
    if (c === "LeanArgsSpaceSeparated" || c === "LeanArgsNewLineSeparated" || c === "LeanStatements") {
      seen.add(arg);
      for (const child of arg.args || []) collectArg(child);
      return;
    }
    if (c === "LeanBrace" || c === "LeanParenthesis" || c === "LeanBracket") {
      seen.add(arg);
      collectArg(arg.arg ?? arg.args?.[0]);
    }
  };
  collectArg(sig.colon?.lhs);
  return colons;
}

function clearEnvName(env, name) {
  env.propVars.delete(name);
  env.predicateArity.delete(name);
  env.dataVars.delete(name);
}

function defineBinder(env, name, typeNode) {
  if (!name) return;
  clearEnvName(env, name);
  const type = stripExprWrapper(typeNode);
  if (cls(type) === "LeanToken" && type.text === "Prop") {
    env.propVars.add(name);
    return;
  }
  const arity = predicateTypeArity(type);
  if (arity > 0) env.predicateArity.set(name, arity);
  else env.dataVars.add(name);
}

function markPropAtoms(node, env) {
  const n = stripExprWrapper(node);
  if (!n || typeof n !== "object") return;
  const c = cls(n);
  if (c === "LeanToken") {
    if (n.text && n.text !== "Prop" && n.text !== "Type" && n.text !== "Sort")
      env.propVars.add(n.text);
    return;
  }
  if (c === "Lean_rightarrow") {
    markPropAtoms(n.lhs ?? n.args?.[0], env);
    markPropAtoms(n.rhs ?? n.args?.[1], env);
    return;
  }
  if (c === "Lean_lnot" || c === "LeanNot") {
    markPropAtoms(n.arg ?? n.args?.[0], env);
    return;
  }
  if (c === "Lean_land" || c === "Lean_lor" || c === "Lean_leftrightarrow") {
    markPropAtoms(n.lhs ?? n.args?.[0], env);
    markPropAtoms(n.rhs ?? n.args?.[1], env);
    return;
  }
  if (isQuantifierNode(n)) {
    markPropAtoms(n.scope ?? n.args?.[1], env);
  }
}

function inferPropAtoms(node, env) {
  const n = stripExprWrapper(node);
  if (!n || typeof n !== "object") return;
  const c = cls(n);
  if (c === "Lean_rightarrow") {
    inferPropAtoms(n.lhs ?? n.args?.[0], env);
    inferPropAtoms(n.rhs ?? n.args?.[1], env);
    return;
  }
  if (c === "Lean_lnot" || c === "LeanNot") {
    markPropAtoms(n.arg ?? n.args?.[0], env);
    return;
  }
  if (c === "Lean_land" || c === "Lean_lor" || c === "Lean_leftrightarrow") {
    markPropAtoms(n.lhs ?? n.args?.[0], env);
    markPropAtoms(n.rhs ?? n.args?.[1], env);
    return;
  }
  if (isQuantifierNode(n)) {
    inferPropAtoms(n.scope ?? n.args?.[1], env);
  }
}

function buildLemmaEnv(sig) {
  const env = { propVars: new Set(), predicateArity: new Map(), dataVars: new Set() };
  const binders = signatureBinderColons(sig);
  const entries = [];
  for (const colon of binders) {
    const names = collectBinderNames(colon.lhs ?? colon.args?.[0]);
    const typeNode = colon.rhs ?? colon.args?.[1];
    entries.push({ names, typeNode });
    for (const name of names) defineBinder(env, name, typeNode);
  }
  for (const { typeNode } of entries) {
    if (typeNode) inferPropAtoms(typeNode, env);
  }
  return env;
}

function cloneEnv(env) {
  return {
    propVars: new Set(env.propVars),
    predicateArity: new Map(env.predicateArity),
    dataVars: new Set(env.dataVars),
  };
}

function bindQuantifierEnv(bound, env) {
  const local = cloneEnv(env);
  const visit = (node) => {
    if (!node || typeof node !== "object") return;
    const c = cls(node);
    if (c === "LeanToken") {
      defineBinder(local, node.text, null);
      return;
    }
    if (c === "LeanColon") {
      const names = collectBinderNames(node.lhs ?? node.args?.[0]);
      const typeNode = node.rhs ?? node.args?.[1];
      for (const name of names) defineBinder(local, name, typeNode);
      return;
    }
    if (c === "LeanCond") {
      visit(node.lhs ?? node.args?.[0]);
      return;
    }
    if (c === "LeanAssign") {
      visit(node.lhs ?? node.args?.[0]);
      return;
    }
    if (c === "LeanParenthesis" || c === "LeanBrace" || c === "LeanBracket") {
      const arg = node.arg ?? node.args?.[0];
      if (cls(arg) === "LeanColon") {
        visit(arg);
        return;
      }
      visit(arg);
      return;
    }
    if (c === "LeanArgsSpaceSeparated" || c === "LeanArgsNewLineSeparated" ||
        c === "LeanArgsIndented" || c === "LeanStatements") {
      for (const child of node.args || []) visit(child);
    }
  };
  visit(bound);
  return local;
}

function isPropApplication(node, env) {
  const args = (node.args || []).filter((a) => {
    const c = cls(a);
    return c && c !== "LeanCaret" && c !== "LeanLineComment";
  });
  const head = stripExprWrapper(args[0]);
  if (!head) return false;
  let headName = null;
  if (cls(head) === "LeanToken") headName = head.text;
  else if (cls(head) === "LeanProperty" && cls(head.lhs) === "LeanToken" && cls(head.rhs) === "LeanToken")
    headName = `${head.lhs.text}.${head.rhs.text}`;
  if (headName && env.predicateArity.has(headName)) {
    const arity = env.predicateArity.get(headName);
    return args.length - 1 >= arity;
  }
  try {
    if (typeof node.isProp === "function" && node.isProp({}) === true) return true;
  } catch {
    // parser isProp expects declaration vars; the local env above is authoritative
  }
  return false;
}

function isPropNode(rawNode, env) {
  const node = stripExprWrapper(rawNode);
  if (!node || typeof node !== "object") return false;
  const c = cls(node);
  if (c === "LeanToken") {
    const text = node.text || "";
    if (env.dataVars.has(text)) return false;
    if (env.propVars.has(text)) return true;
    return KNOWN_PROP_TOKENS.has(text);
  }
  if (c === "Lean_rightarrow") {
    return isPropNode(node.lhs ?? node.args?.[0], env) &&
      isPropNode(node.rhs ?? node.args?.[1], env);
  }
  if (isQuantifierNode(node)) return true;
  if (LOGICAL_CONNECTIVES.has(c)) return true;
  if (c === "LeanArgsSpaceSeparated") return isPropApplication(node, env);
  if (c === "LeanProperty") {
    try {
      if (typeof node.isProp === "function" && node.isProp({}) === true) return true;
    } catch {
      // fall through
    }
    return false;
  }
  if (c === "LeanColon") return isPropNode(node.rhs ?? node.args?.[1], env);
  try {
    if (typeof node.isProp === "function" && node.isProp({}) === true) return true;
  } catch {
    // fall through
  }
  return false;
}

function setArrowPathToken(node, token) {
  Object.defineProperty(node, "pathToken", {
    value: token,
    configurable: true,
    enumerable: false,
  });
}

function classifyExpression(node, env, propContext, seen) {
  if (!node || typeof node !== "object" || seen.has(node)) return;
  seen.add(node);
  const c = cls(node);
  if (c === "LeanLineComment" || c === "LeanCaret") return;
  if (c === "Lean_rightarrow") {
    const lhs = node.lhs ?? node.args?.[0];
    const rhs = node.rhs ?? node.args?.[1];
    const isImp = propContext || (isPropNode(lhs, env) && isPropNode(rhs, env));
    setArrowPathToken(node, isImp ? "Imp" : "Function");
    classifyExpression(lhs, env, isImp, seen);
    classifyExpression(rhs, env, isImp, seen);
    return;
  }
  if (LOGICAL_CONNECTIVES.has(c)) {
    for (const child of meaningfulChildren(node)) classifyExpression(child, env, true, seen);
    return;
  }
  if (isQuantifierNode(node)) {
    const bound = node.bound ?? node.args?.[0];
    const scope = node.scope ?? node.args?.[1];
    classifyExpression(bound, env, false, seen);
    const localEnv = bindQuantifierEnv(bound, env);
    classifyExpression(scope, localEnv, true, seen);
    return;
  }
  if (c === "LeanParenthesis" || c === "LeanBrace" || c === "LeanBracket") {
    const arg = node.arg ?? node.args?.[0];
    classifyExpression(arg, env, propContext, seen);
    return;
  }
  if (c === "LeanStatements" || c === "LeanArgsNewLineSeparated" || c === "LeanArgsIndented") {
    for (const child of meaningfulChildren(node)) classifyExpression(child, env, propContext, seen);
    return;
  }
  if (c === "LeanColon") {
    const lhs = node.lhs ?? node.args?.[0];
    const rhs = node.rhs ?? node.args?.[1];
    classifyExpression(lhs, env, false, seen);
    classifyExpression(rhs, env, false, seen);
    return;
  }
  for (const child of node.args || []) classifyExpression(child, env, false, seen);
}

function annotateLemmaArrows(sig, givens) {
  const env = buildLemmaEnv(sig);
  const seen = new Set();
  const conclusion = conclusionNode(sig.colon);
  if (conclusion) inferPropAtoms(conclusion, env);
  for (const given of givens) {
    if (given?.typeNode) inferPropAtoms(given.typeNode, env);
  }
  if (conclusion) classifyExpression(conclusion, env, false, seen);
  for (const given of givens) {
    if (given?.typeNode) classifyExpression(given.typeNode, env, false, seen);
  }
}

const EXPRESSION_RELATIONS = new Map([
  ["=", "eq"], ["<", "lt"], ["≤", "le"], [">", "gt"], ["≥", "ge"],
  ["≠", "ne"], ["↔", "is"], ["∈", "in"], ["∧", "et"], ["∨", "ou"], ["≃", "as"],
  ["≪", "ll"], ["≫", "gg"], ["∣", "dvd"],
]);

function expressionRelation(node) {
  const expr = unwrapParen(node);
  if (expr?.args?.length !== 2) return null;
  if (expr.operator === "=" && expr.superscript === "ᵐ") return "ae";
  return expr.superscript ? null : EXPRESSION_RELATIONS.get(expr.operator) ?? null;
}

/** Constructor and literal nodes. A hole `_` is not a node. */
function pathNodeCount(regex) {
  if (!regex) return 0;
  let tree;
  try {
    tree = parseRegexTree(regex);
  } catch {
    return 0;
  }
  let count = 0;
  (function walk(node) {
    if (!node) return;
    if (node.kind === "tok") {
      if (node.text.replace(/_/g, "") !== "") count++;
      return;
    }
    for (const child of node.children || []) walk(child);
  })(tree);
  return count;
}

// In an integral, Lean's postfix measure can wrap a compound integrand
// as [body, {Deriv: [measure]}]. A generic application array is a path
// hole, but here the named body still distinguishes e.g. ∫ ∫ from ∫ f * ∫.
function integralPathShape(value) {
  if (!value || typeof value !== "object") return value;
  if (Array.isArray(value)) return value.map(integralPathShape);
  const entries = Object.entries(value);
  if (entries.length !== 1) return value;
  const [[key, args]] = entries;
  if (!Array.isArray(args)) return value;
  const children = args.map(integralPathShape);
  const body = children[1];
  if (key === "Integral" && Array.isArray(body) && body.length === 2 &&
      body[0] && typeof body[0] === "object" && !Array.isArray(body[0]) &&
      Array.isArray(body[1]?.Deriv)) children[1] = body[0];
  return { [key]: children };
}

function expressionPathPart(node) {
  const expr = unwrapParen(node);
  const limit = limitPredicate(expr);
  const relation = expressionRelation(expr);
  let fingerprint = integralPathShape((limit?.operand ?? expr).toJSON());
  if (limit) {
    fingerprint = { [limit.predicate]: fingerprint };
    if (limit.innerNot) fingerprint = { Not: fingerprint };
    if (limit.outerNot) fingerprint = { Not: fingerprint };
  }
  const json = relation === "ae" && fingerprint.Eq ? { MEq: fingerprint.Eq } : fingerprint;
  const patterns = json2pathPatterns(json);
  const named = patterns.filter((pattern) => validModuleComponentBasic(pattern.token));
  const baseRegex = json2regex(json);
  // Every non-base pattern is an S-plural collapse, which retains at least
  // the outer constructor and the repeated constructor in one head.
  const descriptive = named.filter(({ regex }) => regex !== baseRegex || pathNodeCount(regex) >= MIN_PATH_NODES);
  const pool = descriptive.length ? descriptive : named;
  let token = "";
  let regex = "";
  for (const pattern of pool) {
    if (!token || pattern.token.length < token.length) {
      token = pattern.token;
      regex = pattern.regex;
    }
  }
  return { node: expr, token, regex, patterns };
}

/** Leave 22 characters for `E:/github/py/Lemma/` and `.py` in a 256-character path. */
const MODULE_PATH_MAX = 234;

/**
 * A path token must keep at least two tree nodes when the expression has them.
 * `All` alone does not say what was quantified; `All_Differentiable` does.
 */
const MIN_PATH_NODES = 2;

function parseRegexTree(regex) {
  const tokens = regex.match(/[()]|[^()]+/g) ?? [];
  let index = 0;
  function seq() {
    const children = [];
    while (index < tokens.length && tokens[index] !== ")") {
      if (tokens[index] === "(") {
        index++;
        children.push(group());
      } else {
        children.push({ kind: "tok", text: tokens[index++] });
      }
    }
    return { kind: "seq", children };
  }
  function group() {
    const body = seq();
    if (tokens[index++] !== ")") throw new Error("Unclosed regex group");
    return { kind: "group", children: body.children };
  }
  return seq();
}

function serializeRegexTree(node) {
  if (node.kind === "tok") return node.text;
  if (node.kind === "group") return "(" + node.children.map(serializeRegexTree).join("") + ")";
  return node.children.map(serializeRegexTree).join("");
}

/** Every group, deepest first, so a leaf is dropped before its parent. */
function groupsDeepestFirst(node, parent, index, depth, acc) {
  if (!node || node.kind === "tok") return;
  if (node.kind === "group" && parent) acc.push({ parent, index, depth });
  for (const [i, child] of (node.children || []).entries()) {
    groupsDeepestFirst(child, node.kind === "group" ? node : node, i, depth + 1, acc);
  }
}

/**
 * Drop one leaf group and rebuild the path token. A leaf that the suggestion
 * already ignores is skipped in favour of the next deepest group that actually
 * shortens the token.
 * @returns {{ regex: string, token: string } | null}
 */
function dropPathLeaf(regex, previousToken) {
  let tree;
  try {
    tree = parseRegexTree(regex);
  } catch {
    return null;
  }
  const groups = [];
  groupsDeepestFirst(tree, null, 0, 0, groups);
  groups.sort((a, b) => b.depth - a.depth);
  for (const { parent, index } of groups) {
    const removed = parent.children.splice(index, 1);
    const next = serializeRegexTree(tree);
    let token = "";
    try {
      token = dag2suggession(regex2dag(next));
    } catch {
      token = "";
    }
    const nodes = pathNodeCount(next);
    if (nodes < MIN_PATH_NODES && pathNodeCount(regex) >= MIN_PATH_NODES) {
      parent.children.splice(index, 0, ...removed);
      continue;
    }
    if (validModuleComponentBasic(token) && token.length < previousToken.length) {
      return { regex: next, token };
    }
    parent.children.splice(index, 0, ...removed);
  }
  return null;
}

/** Comparison relations whose two identical sides collapse to one infix token. */
const SELF_INFIX_RELATIONS = new Set(["lt", "le", "gt", "ge", "ne"]);

/** `Mul.lt.Mul` (same token on both sides, non-`eq`) → a single `LtMulS` token. */
function isSelfInfix(part) {
  return !!part.relation
    && SELF_INFIX_RELATIONS.has(part.relation)
    && isRealPathToken(part.left?.token)
    && isRealPathToken(part.right?.token)
    && part.left.token === part.right.token;
}

function selfInfixToken(part) {
  return part.relation[0].toUpperCase() + part.relation.slice(1) + part.left.token + "S";
}

function splitRelation(part) {
  return part.relation && isRealPathToken(part.left?.token) && isRealPathToken(part.right?.token);
}

// An iff has two independent conclusions. Split each relation only when
// both operands contribute names, so e.g. x ∈ Ioc a b remains In_Ioc.
function conclusionPart(node, parent) {
  const flat = expressionPathPart(node);
  const relation = expressionRelation(flat.node);
  if (!relation || (parent && parent !== "is" && !(parent === "et" && relation === "et"))) return flat;
  const [left, right] = flat.node.args.map(child =>
    relation === "is" || relation === "et" ? conclusionPart(child, relation) : expressionPathPart(child));
  if (parent && relation === "eq" && isRealPathToken(left.token) && left.token === right.token) return left;
  return { ...flat, relation, left, right };
}

function relationPathToken(part) {
  if (isSelfInfix(part)) return selfInfixToken(part);
  if (splitRelation(part)) {
    return `${relationPathToken(part.left)}.${part.relation}.${relationPathToken(part.right)}`;
  }
  return (part.flat ?? part).token;
}

/** Marker inserted between top-level conjunct tokens (e.g. `A.et.B`). */
const CONJUNCTION_MARKER = "et";

function implicationPathToken(part, prefixOnly = false) {
  if (prefixOnly) return part.flat?.token || relationPathToken(part);
  return relationPathToken(part);
}

/** Join the conclusion's conjunct tokens, placing the `et` marker between them. */
function joinImplyTokens(parts) {
  const prefixOnly = parts.length > 1;
  return parts.map((part) => implicationPathToken(part, prefixOnly)).join(`.${CONJUNCTION_MARKER}.`);
}

function modulePath(section, implyParts, givenParts) {
  const imply = joinImplyTokens(implyParts);
  // `of` is omitted: givens follow the conclusion tokens directly, one token each.
  return [section, imply, ...givenParts.map((part) => part.token)].join(".");
}

/**
 * When the suggested module exceeds the budget, drop one leaf from
 * every imply token and every given token, and repeat. Each tree loses the
 * same number of leaves until the path fits or no tree has a leaf left.
 */
function fitModulePath(section, implyParts, givenParts, max = MODULE_PATH_MAX) {
  const trees = [];
  function collect(part) {
    trees.push(part.flat ?? part);
    if (part.left) collect(part.left);
    if (part.right) collect(part.right);
  }
  implyParts.forEach(collect);
  for (const part of givenParts) trees.push(part);
  let guard = 0;
  // Collapse redundant `X.eq.X` before measuring the final name.
  let suggestion = collapseEqSelf(modulePath(section, implyParts, givenParts));
  while (suggestion.length > max && guard++ < 500) {
    let dropped = 0;
    for (const tree of trees) {
      if (!tree?.regex) continue;
      const next = dropPathLeaf(tree.regex, tree.token);
      if (!next || next.token.length >= tree.token.length) continue;
      tree.regex = next.regex;
      tree.token = next.token;
      dropped++;
    }
    if (!dropped) break;
    suggestion = collapseEqSelf(modulePath(section, implyParts, givenParts));
  }
  if (suggestion.length > max) {
    throw new Error(`Could not shorten the lemma module path to ${max} characters (got ${suggestion.length})`);
  }
  return suggestion;
}

/** A usable path token: non-empty and not the `_` placeholder. */
function isRealPathToken(token) {
  return typeof token === "string" && token.length > 0 && token !== "_";
}

/** Suggest a dotted lemma path using the base and plural expression DAGs. */
export function suggestExpressionPath(filePath, lemmaName, options = {}) {
  const { sig, section, givens, lemma, constructorOrder } = readPathSignature(filePath, lemmaName, options);
  annotateLemmaArrows(sig, givens);
  const conclusion = conclusionNode(sig.colon);
  if (!conclusion) throw new Error("Could not find the lemma conclusion");
  const implyParts = (splitTopConjunction(conclusion, true) ?? [conclusion]).map((node) => {
    const { relation, left, right, ...flat } = conclusionPart(node);
    if (!relation) return { flat };
    return { flat, relation, left, right };
  });
  const givenParts = givens.map(({ name, typeNode }) => ({
    name,
    ...expressionPathPart(typeNode),
  }));
  if (!constructorOrder) givenParts.reverse();
  for (const part of implyParts) {
    if (!relationPathToken(part)) throw new Error("Could not generate a path token for a conclusion");
  }
  for (const part of givenParts) {
    if (!part.token) throw new Error(`Could not generate a path token for hypothesis ${part.name}`);
  }
  const path = fitModulePath(section, implyParts, givenParts);
  const imply = joinImplyTokens(implyParts);
  const givenText = givenParts.map((part) => part.token).join(".");
  return { section, imply, givens: givenText, path, implyParts, givenParts, ...declarationWarnings(lemma, getLemmaName(lemma)) };
}

/**
 * Whether `suggested` already names a different Lemma file. Renaming into an
 * occupied destination requires `scripts/lemmaMove.js ... --suffix`; when the
 * suggestion is the source file's own path, no rename is needed.
 */
export function suggestedPathCollision(filePath, suggested, options = {}) {
  if (!suggested) return false;
  const abs = options.file ? path.resolve(options.file) : path.resolve(filePath);
  const target = path.join(LEMMA_ROOT, ...String(suggested).split(".")) + ".lean";
  if (path.resolve(target) === abs) return false;
  return fs.statSync(target, { throwIfNoEntry: false })?.isFile() ?? false;
}

/**
 * Report `@[path]` sublemmas whose own suggested path differs from the file's
 * suggested `path`. Returns an object mapping each offending sublemma name to
 * its divergent canonical path; `main` and declarations without `@[path]` are
 * excluded. A sublemma whose suggestion throws gets `null` instead of aborting.
 */
export function pathInconsistencies(filePath, lemmaName, options = {}) {
  const abs = options.file ? path.resolve(options.file) : path.resolve(filePath);
  const source = options.source != null
    ? String(options.source).replace(/\r\n/g, "\n")
    : fs.readFileSync(abs, "utf8").replace(/\r\n/g, "\n");
  const ast = options.ast ?? compileLemmaSource(source);
  const base = options.basePath != null
    ? { path: options.basePath }
    : suggestExpressionPath(filePath, lemmaName, { ...options, source, ast });
  const inconsistencies = {};
  for (const lemma of extractLemmas(ast)) {
    if (!hasPathAttr(lemma)) continue;
    const name = getLemmaName(lemma);
    if (!name || name === "main") continue;
    let lemmaPath;
    try {
      lemmaPath = suggestExpressionPath(filePath, name, { ...options, source, ast }).path;
    } catch {
      inconsistencies[name] = null;
      continue;
    }
    if (lemmaPath !== base.path) inconsistencies[name] = lemmaPath;
  }
  return inconsistencies;
}

/**
 * Parse a lemma file offline and return its conclusion as a `toJSON()` tree.
 *
 * Much cheaper than `suggestExpressionPath`: it skips the section bookkeeping
 * (which is what makes a whole-tree scan slow) and is meant for building a
 * structural search index, see `scripts/leanExprSearch.js`.
 *
 * @param {string} filePath - path to the `.lean` file (relative to the cwd or absolute).
 * @param {string} [lemmaName] - pick this lemma instead of the main one.
 * @param {{ file?: string, source?: string, lemmaId?: number }} [options]
 * @returns {object} the conclusion node's JSON tree.
 */
/** The AST node of a lemma conclusion (`lemma main` after `-- imply`). */
export function conclusionNodeOf(filePath, lemmaName, options = {}) {
  const abs = options.file ? path.resolve(options.file) : path.resolve(filePath);
  const source = options.source != null
    ? String(options.source).replace(/\r\n/g, "\n")
    : fs.readFileSync(abs, "utf8").replace(/\r\n/g, "\n");
  const ast = compileLemmaSource(source);
  const { lemma, index } = selectLemma(ast, lemmaName, options.lemmaId);
  if (!lemma) throw new Error("No LeanLemma found");
  // `lemma_id` of the fingerprinted declaration, for axiom.inverted postings.
  if (options.location && typeof options.location === "object") {
    options.location.lemmaId = Math.max(0, index);
  }
  const sig = extractSignature(lemma);
  if (!sig) throw new Error("Could not find lemma signature");
  const conclusion = conclusionNode(sig.colon);
  if (!conclusion) throw new Error("Could not find the lemma conclusion");
  return conclusion;
}

export function conclusionJson(filePath, lemmaName, options = {}) {
  return conclusionNodeOf(filePath, lemmaName, options).toJSON();
}

/** Fingerprint tree: free leaves `$n`, binders De Bruijn `?n`. */
export function conclusionSearchJson(filePath, lemmaName, options = {}) {
  return conclusionNodeOf(filePath, lemmaName, options).toJSON({ leaves: new Map(), binders: [] });
}

function searchContext() {
  return { leaves: new Map(), binders: [] };
}

/** Proof steps in the same source-level positions as `render2vue(null)`. */
function proofStepsOf(lemma) {
  const L = Lean.classes;
  const assign = (lemma.args || []).find((a) => cls(a) === "LeanAssign");
  const proof = assign?.rhs ?? assign?.args?.[1];
  if (!proof) return [];
  const root = proof instanceof L.LeanBy ? proof.arg : proof;
  if (!root) return [];
  const list = (proof instanceof L.LeanCalc ? [proof] : (root.args || [root]))
    .filter((s) => !(s instanceof L.LeanCaret))
    .filter((s, i) => !(i === 0 && s instanceof L.LeanLineComment && s.text === "proof"));
  const syntax = {};
  const statements = [];
  for (const statement of list) statements.push(...statement.split(syntax));
  const steps = [];
  let current = [];
  for (const statement of statements) {
    if (statement instanceof L.LeanLet || statement instanceof L.LeanTactic) {
      current.push(statement);
      steps.push(current);
      current = [];
    } else {
      current.push(statement);
    }
  }
  if (current.length) steps.push(current);
  return steps;
}

function withoutTacticJson(json) {
  if (Array.isArray(json)) {
    return json.map(withoutTacticJson).filter((item) => item !== null);
  }
  if (json && typeof json === "object") {
    // LeanTactic.toJSON() always carries `modifiers`; nested `by` terms can
    // therefore be removed after an enclosing mathematical application renders.
    if (Object.hasOwn(json, "modifiers")) return null;
    return Object.fromEntries(
      Object.entries(json)
        .map(([key, value]) => [key, withoutTacticJson(value)])
        .filter(([, value]) => value !== null),
    );
  }
  return json;
}

/**
 * Collect mathematical expressions below a proof step without indexing tactic
 * names as expression heads. In particular, `have h : P := proof` contributes
 * the asserted proposition `P` only: the proof term (`Real.cos_sq_add_sin_sq θ`)
 * is not mathematics, and its LaTeX would just print the lemma name.
 */
function appendProofMath(node, ctx, out, onNode = null) {
  if (!node || typeof node !== "object") return;
  const L = Lean.classes;
  if (node instanceof L.LeanLineComment || node instanceof L.LeanCaret) return;
  if (node instanceof L.LeanAssign) {
    const lhs = node.lhs ?? node.args?.[0];
    const rhs = node.rhs ?? node.args?.[1];
    if (lhs instanceof L.LeanColon) {
      appendProofMath(lhs.rhs ?? lhs.args?.[1], ctx, out, onNode);
      return;
    }
    appendProofMath(lhs, ctx, out, onNode);
    appendProofMath(rhs, ctx, out, onNode);
    return;
  }
  if (node instanceof L.LeanColon) {
    appendProofMath(node.rhs ?? node.args?.[1], ctx, out, onNode);
    return;
  }
  const containers = [
    L.LeanLet, L.LeanTactic, L.LeanShow, L.LeanBy, L.LeanCalc, L.LeanIte,
    L.LeanStatements, L.LeanArgsNewLineSeparated, L.LeanArgsIndented,
    L.LeanBracket, L.LeanParenthesis, L.LeanArgsCommaSeparated,
    L.LeanFrom,
    L.LeanSequentialTacticCombinator, L.LeanUsing, L.LeanWith,
  ].filter(Boolean);
  if (containers.some((Ctor) => node instanceof Ctor)) {
    for (const arg of node.args || []) appendProofMath(arg, ctx, out, onNode);
    return;
  }
  if (typeof node.toJSON === "function") {
    const json = withoutTacticJson(node.toJSON(ctx));
    if (json !== null) {
      out.push(json);
      if (onNode) onNode(node, json);
    }
  }
}

/**
 * Given / imply-conjunct / proof-step documents of one declaration.
 * Throws when the declaration has no parseable signature.
 */
function documentsForLemma(lemma, lemmaId, withProof = true) {
  const sig = extractSignature(lemma);
  if (!sig) throw new Error("Could not find lemma signature");
  const conclusion = conclusionNode(sig.colon);
  if (!conclusion) throw new Error("Could not find the lemma conclusion");

  const documents = [];
  const givens = extractGivens(sig);
  givens.forEach(({ typeNode }, latexId) => {
    documents.push({ json: typeNode.toJSON(searchContext()), lemmaId, section: "given", latexId });
  });

  const implyParts = splitTopConjunction(conclusion, true) ?? [conclusion];
  implyParts.forEach((node, latexId) => {
    documents.push({ json: node.toJSON(searchContext()), lemmaId, section: "imply", latexId });
  });

  if (withProof) {
    proofStepsOf(lemma).forEach((step, latexId) => {
      const json = [];
      const ctx = searchContext();
      for (const node of step) appendProofMath(node, ctx, json);
      documents.push({ json, lemmaId, section: "proof", latexId });
    });
  }

  return { conclusion, documents };
}

/**
 * Extract every searchable formula from the selected declaration. The whole
 * imply tree remains the metadata fingerprint used by exact conclusion search;
 * postings point at individual given / imply-conjunct / proof-step formulas.
 *
 * `options.allLemmas` also collects the same sections for every other
 * declaration in the file (private helpers included), so the lemma page can
 * answer hover requests for their conclusions and proof steps.
 *
 * @returns {{ lemmaId: number, fingerprint: object, documents: {json: object|object[], lemmaId: number, section: 'given'|'imply'|'proof', latexId: number}[] }}
 */
export function lemmaSearchDocuments(filePath, lemmaName, options = {}) {
  const abs = options.file ? path.resolve(options.file) : path.resolve(filePath);
  const source = options.source != null
    ? String(options.source).replace(/\r\n/g, "\n")
    : fs.readFileSync(abs, "utf8").replace(/\r\n/g, "\n");
  const ast = compileLemmaSource(source);
  const { lemma, index } = selectLemma(ast, lemmaName);
  if (!lemma) throw new Error("No LeanLemma found");
  const lemmaId = Math.max(0, index);
  if (options.location && typeof options.location === "object") options.location.lemmaId = lemmaId;
  const { conclusion, documents } = documentsForLemma(lemma, lemmaId, !options.omitProof);
  if (options.allLemmas) {
    extractLemmas(ast).forEach((other, otherId) => {
      if (otherId === lemmaId) return;
      try {
        documents.push(...documentsForLemma(other, otherId, !options.omitProof).documents);
      } catch {
        // a sub-declaration without a parseable signature contributes nothing
      }
    });
  }

  return { lemmaId, fingerprint: conclusion.toJSON(searchContext()), documents };
}

/**
 * Source AST nodes of one section formula, in the same order as
 * `lemmaSearchDocuments`. Used by search results to render the formula that
 * actually matched instead of the conclusion.
 */
export function sectionFormulaNodes(filePath, section, latexId, lemmaId) {
  const ast = compile(fs.readFileSync(filePath, "utf8"));
  const { lemma } = selectLemma(ast, undefined, lemmaId);
  const sig = extractSignature(lemma);
  if (!sig) return [];
  const nodeItem = (node) => {
    if (!node) return [];
    try {
      return [{ node, json: node.toJSON(searchContext()) }];
    } catch {
      return [];
    }
  };
  if (section === "given") {
    const givens = extractGivens(sig);
    return nodeItem(givens[latexId]?.typeNode);
  }
  const conclusion = conclusionNode(sig.colon);
  if (!conclusion) return [];
  if (section === "imply") {
    const parts = splitTopConjunction(conclusion, true) ?? [conclusion];
    return nodeItem(parts[latexId]);
  }
  if (section === "proof") {
    const step = proofStepsOf(lemma)[latexId];
    if (!step) return [];
    const items = [];
    const ctx = searchContext();
    for (const node of step) appendProofMath(node, ctx, [], (n, json) => items.push({ node: n, json }));
    return items;
  }
  return [];
}

function expressionPathSegments(candidate) {
  const normalized = String(candidate).replace(/\\/g, "/");
  const relative = path.isAbsolute(normalized) ? path.relative(LEMMA_ROOT, normalized) : normalized;
  return relative.replace(/\.lean$/, "").replace(/^Lemma[./]/, "").split(/[./]/);
}

/** Render `{ token, regex, ok, lean }` rows as the four-column markdown table. */
function renderTable(rows) {
  const cell = (value) => String(value ?? "—").replace(/\|/g, "\\|").replace(/[\r\n]+/g, " ");
  return [
    "| token | regex | verdict | lean |",
    "| --- | --- | --- | --- |",
    ...rows.map(({ token, regex, ok, lean }) =>
      `| ${cell(token)} | ${cell(regex)} | ${ok ? "√" : "×"} | ${cell(lean)} |`),
  ].join("\n");
}

/** Check a dotted or filesystem lemma path against the parsed statement. */
export function checkExpressionPath(filePath, candidate, lemmaName, options = {}) {
  const suggestion = suggestExpressionPath(filePath, lemmaName, options);
  const [section, ...parts] = expressionPathSegments(candidate);
  const rows = [];
  const lean = (node) => String(node ?? "").replace(/\s+/g, " ").trim();
  const row = (part, token, regex, ok, node) => rows.push({ part, token, regex, ok, lean: lean(node) });
  const match = (part, token, expression) => {
    const patterns = expression?.patterns ?? [];
    const hit = patterns.find(({ regex }) => suggestionMatches(regex, token));
    row(part, token, (hit ?? patterns[0])?.regex, !!hit, expression?.node);
  };
  // The section and the `et` connective are part of the path but not rows;
  // they still take part in the verdict (reported below the table when wrong).
  const notes = [];
  let ok = section === suggestion.section;
  if (!ok) notes.push(`section "${section}" ≠ "${suggestion.section}"`);
  // A single binary-relation conclusion consumes `left.relation.right`; a
  // top-level conjunction consumes one prefix token per conjunct; other units
  // consume one token.
  const prefixOnlyImplies = suggestion.implyParts.length > 1;
  const consume = (part, label, segmentAt, prefixOnly = false) => {
    if (prefixOnly) {
      match(label, segmentAt(), part.flat ?? part);
      return;
    }
    if (isSelfInfix(part)) {
      const got = segmentAt();
      row(label, got, part.left?.regex, got === selfInfixToken(part), part.left?.node);
      return;
    }
    if (splitRelation(part)) {
      consume(part.left, `${label} LHS`, segmentAt);
      const got = segmentAt();
      row(`${label} relation`, got, part.relation, got === part.relation, null);
      consume(part.right, `${label} RHS`, segmentAt);
      return;
    }
    match(label, segmentAt(), part.flat ?? part);
  };
  let index = 0;
  const nextPart = () => parts[index++];
  suggestion.implyParts.forEach((part, i) => {
    consume(part, `Conclusion ${i + 1}`, nextPart, prefixOnlyImplies);
    if (i < suggestion.implyParts.length - 1 && parts[index] === CONJUNCTION_MARKER) index++;
  });
  // Everything after the conclusion tokens is the givens (no `of` marker).
  const givens = parts.slice(index);
  let gi = 0;
  const nextGiven = () => givens[gi++];
  for (const [i, expected] of suggestion.givenParts.entries()) {
    consume(expected, `Given ${i + 1} (${expected.name})`, nextGiven);
  }
  while (gi < givens.length) row("Extra given", nextGiven(), undefined, false, null);
  const table = [
    renderTable(rows),
    ...(notes.length ? ["", `× ${notes.join("; ")}`] : []),
  ].join("\n");
  return { ok: ok && rows.every((entry) => entry.ok), path: suggestion.path, rows, notes, table,
    ...(suggestion.warnings && { warnings: suggestion.warnings }) };
}

/**
 * Check a *proposed* dotted path against each top-level semantic unit (conclusion
 * LHS / RHS and every given) of the parsed statement.
 *
 * The first segment is the root/namespace and `et` is a connective marker:
 * none of them is a row. A unit is consistent only when its segment matches one of
 * the regexes its Lean expression yields as a whole.
 */
export function checkProposedPath(filePath, candidate, lemmaName, options = {}) {
  const suggestion = suggestExpressionPath(filePath, lemmaName, options);
  const [, ...proposed] = expressionPathSegments(candidate);
  const rows = [];
  let index = 0;
  const lean = (part) => String(part?.node ?? "").replace(/\s+/g, " ").trim();

  const addRow = (segment, part, label) => {
    const patterns = part?.patterns ?? [];
    if (!segment) {
      rows.push({
        token: "(missing)", lean: lean(part), regex: patterns[0]?.regex, ok: false,
        mode: "missing", detail: `missing ${label} segment`,
      });
      return;
    }
    const whole = patterns.find(({ regex }) => suggestionMatches(regex, segment));
    if (whole) {
      rows.push({ token: segment, lean: lean(part), regex: whole.regex, ok: true, mode: "whole" });
      return;
    }
    rows.push({ token: segment, lean: lean(part), regex: patterns[0]?.regex, ok: false, mode: "no" });
  };
  const surplus = (segment) => {
    rows.push({ token: segment, lean: "(unexpected segment)", regex: undefined, ok: false, mode: "surplus", detail: "surplus segment" });
  };

  const relationRow = (segment, part, label) => {
    const ok = segment === part.relation;
    rows.push({
      token: segment ?? "(missing)", lean: "", regex: part.relation, ok,
      mode: ok ? "relation" : segment ? "no" : "missing",
      detail: ok ? undefined : segment ? `expected relation "${part.relation}"` : `missing ${label} segment`,
    });
  };
  const prefixOnlyImplies = suggestion.implyParts.length > 1;
  const consume = (part, label, segmentAt, prefixOnly = false) => {
    if (prefixOnly) {
      addRow(segmentAt.next(), part.flat ?? part, label);
      return;
    }
    if (isSelfInfix(part)) {
      const seg = segmentAt.next();
      rows.push({ token: seg, lean: lean(part), regex: part.left?.patterns?.[0]?.regex, ok: seg === selfInfixToken(part), mode: "self" });
      return;
    }
    if (splitRelation(part)) {
      consume(part.left, `${label} LHS`, segmentAt);
      relationRow(segmentAt.next(), part, `${label} relation`);
      consume(part.right, `${label} RHS`, segmentAt);
      return;
    }
    addRow(segmentAt.next(), part.flat ?? part, label);
  };
  const partAt = { next: () => proposed[index++], peek: () => proposed[index] };
  suggestion.implyParts.forEach((part, i) => {
    consume(part, `conclusion ${i + 1}`, partAt, prefixOnlyImplies);
    if (i < suggestion.implyParts.length - 1 && partAt.peek() === CONJUNCTION_MARKER) index++;
  });
  const givenSegments = proposed.slice(index);
  let gi = 0;
  const givenAt = { next: () => givenSegments[gi++], peek: () => givenSegments[gi] };
  for (const [i, part] of suggestion.givenParts.entries()) {
    consume(part, `given ${i + 1} (${part.name})`, givenAt);
  }
  while (gi < givenSegments.length) surplus(givenSegments[gi++]);

  const table = renderTable(rows);
  return { ok: rows.every((entry) => entry.ok), path: suggestion.path, rows, table,
    ...(suggestion.warnings && { warnings: suggestion.warnings }) };
}

async function cli() {
  const options = new Map();
  let file;
  const argv = process.argv.slice(2);
  try {
    for (let i = 0; i < argv.length; i++) {
      const arg = argv[i];
      if (arg === "--json" || arg === "--table") options.set(arg, true);
      else if (arg.startsWith("--path=")) {
        const value = arg.slice("--path=".length);
        if (!value) throw new Error("--path requires a value");
        options.set("--path", value);
      } else if (arg === "--lemma" || arg === "--check" || arg === "--from" || arg === "--path") {
        const value = argv[++i];
        if (!value || value.startsWith("-")) throw new Error(`${arg} requires a value`);
        options.set(arg, value);
      } else if (arg.startsWith("-") || file) throw new Error(`Unexpected argument: ${arg}`);
      else file = arg;
    }
    if (!file) throw new Error("Usage: node scripts/lemmaPath.js [--json] [--lemma <name>] [--check <candidate>] [--table [--from <file>] [--path=<proposal>]] <file.lean>");
    const json = options.has("--json");
    const lemmaName = options.get("--lemma");
    if (options.has("--path")) {
      let statement = file;
      if (options.get("--from")) {
        const { resolveStatementFile } = await import("../scripts/implyGivenConsistencyTable.js");
        statement = resolveStatementFile(file, { from: options.get("--from") });
      }
      const report = checkProposedPath(statement, options.get("--path"), lemmaName);
      if (!json) printPathWarnings([report]);
      console.log(json ? JSON.stringify(report, null, 2) : report.table);
      if (!report.ok) process.exitCode = 1;
      return;
    }
    if (options.has("--check") || options.has("--table")) {
      let statement = file;
      let candidate = options.get("--check");
      if (!candidate) {
        const { resolveStatementFile } = await import("../scripts/implyGivenConsistencyTable.js");
        candidate = file;
        statement = resolveStatementFile(candidate, { from: options.get("--from") });
      }
      const report = checkExpressionPath(statement, candidate, lemmaName);
      if (!json) printPathWarnings([report]);
      console.log(json ? JSON.stringify(report, null, 2) : report.table);
      if (!report.ok) process.exitCode = 1;
      return;
    }
    if (options.has("--from")) throw new Error("--from requires --table");
    const source = fs.readFileSync(path.resolve(file), "utf8").replace(/\r\n/g, "\n");
    const ast = compileLemmaSource(source);
    const suggestion = suggestExpressionPath(file, lemmaName, { source, ast });
    const { section, imply, givens, path: suggested, warnings } = suggestion;
    const collision = suggestedPathCollision(file, suggested);
    const inconsistency = pathInconsistencies(file, lemmaName, { source, ast, basePath: suggested });
    console.log(json ? JSON.stringify({ section, imply, givens, path: suggested, collision, inconsistency, warnings }, null, 2) : suggested);
    if (!json) {
      printPathWarnings([suggestion]);
      if (collision) console.log(`warning: collision of path : ${suggested}`);
      for (const [name, expected] of Object.entries(inconsistency)) {
        console.log(`warning: [path-inconsistency] ${name} — ${expected ? "suggested path " + expected : "could not determine a path"}`);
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
