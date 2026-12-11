/**
 * AST support for goto-definition on local field notation (`θ.rotaryOn`).
 *
 * This is deliberately not a source-text binder scanner.  The Lean parser has
 * already built `LeanProperty(receiver, member)` and `LeanColon` binder nodes;
 * this module walks those nodes and applies lexical order/visibility rules.
 */
import fs from 'node:fs/promises';
import path from 'node:path';
import { REPO_ROOT } from './modulePath.js';
import { compile, Lean } from '../parser/lean.js';

const RECEIVER_FIELD_RE = /^([\p{L}_][\p{L}\p{N}_']*)\.([\p{L}_][\p{L}\p{N}_']*)$/u;

let rootRealPromise;

function repoRootReal() {
  rootRealPromise ??= fs.realpath(REPO_ROOT).catch(() => path.resolve(REPO_ROOT));
  return rootRealPromise;
}

function isInside(root, target) {
  return target === root || target.startsWith(root + path.sep);
}

/** Validate and read a repo-relative Lean source without allowing arbitrary reads. */
export async function readRepoLeanSource(relPath) {
  const rel = String(relPath ?? '');
  if (!rel || rel.length > 2048 || rel.includes('\0')) return null;
  if (path.isAbsolute(rel) || path.posix.isAbsolute(rel)) return null;
  const parts = rel.split(/[\\/]/);
  if (parts.some((part) => part === '..' || part === '.git' || /^\.env(?:\.|$)/i.test(part))) {
    return null;
  }
  if (!rel.endsWith('.lean')) return null;

  const abs = path.resolve(REPO_ROOT, ...parts);
  const rootReal = await repoRootReal();
  let real;
  try {
    real = await fs.realpath(abs);
  } catch {
    return null;
  }
  if (!isInside(rootReal, real) || !real.endsWith('.lean')) return null;
  try {
    return await fs.readFile(real, 'utf8');
  } catch {
    return null;
  }
}

/** Parse only through the use line; an incomplete later proof is irrelevant. */
export function sourcePrefixThroughLine(source, line) {
  const lines = String(source).split('\n');
  if (!Number.isInteger(line) || line < 1 || line > lines.length) return null;
  return lines.slice(0, line).join('\n') + '\n';
}

function queryPosition(line, column) {
  const ln = Number(line);
  if (!Number.isInteger(ln) || ln < 1) return null;
  if (column == null || column === '') return { line: ln, column: null };
  const col = Number(column);
  if (!Number.isInteger(col) || col < 1) return null;
  return { line: ln, column: col };
}

function commandHead(node) {
  if (!node) return null;
  if (node instanceof Lean.classes.LeanToken) return node.text || null;
  const args = node.args || [];
  const first = args[0];
  if (first instanceof Lean.classes.LeanToken) return first.text || null;
  if (first?.constructor?.name === 'LeanCaret') {
    const token = args.find((arg) => arg instanceof Lean.classes.LeanToken);
    return token?.text || null;
  }
  return null;
}

/** Names on the left of a binder colon, including grouped `u v : T`. */
function simpleBinderNames(node) {
  const Token = Lean.classes.LeanToken;
  if (node instanceof Token) return node.text ? [node.text] : [];
  if (node instanceof Lean.classes.LeanArgsSpaceSeparated) {
    const names = [];
    for (const arg of node.args) {
      if (!(arg instanceof Token) || !arg.text) return [];
      names.push(arg.text);
    }
    return names;
  }
  return [];
}

function binderFromColon(colon) {
  if (!(colon instanceof Lean.classes.LeanColon)) return null;
  const names = simpleBinderNames(colon.lhs);
  return names.length ? { names, type: colon.rhs, node: colon } : null;
}

/** Extract `let/have θ : T := …`; an untyped pattern still blocks outer names. */
function binderFromLocalDeclaration(node) {
  const C = Lean.classes;
  const first = node?.args?.[0];
  if (!first) return null;

  if (first instanceof C.LeanAssign) {
    const lhs = first.lhs;
    if (lhs instanceof C.LeanColon) {
      const binder = binderFromColon(lhs);
      return binder ? { ...binder, node } : null;
    }
    const names = simpleBinderNames(lhs);
    return names.length ? { names, type: null, node } : null;
  }

  // Some parser layouts represent the typed let as `LeanColon(θ, LeanAssign(...))`.
  if (first instanceof C.LeanColon) {
    const names = simpleBinderNames(first.lhs);
    if (names.length) return { names, type: first.rhs, node };
    if (first.rhs instanceof C.LeanAssign) {
      const lhs = first.rhs.lhs;
      if (lhs instanceof C.LeanColon) {
        const binder = binderFromColon(lhs);
        return binder ? { ...binder, node } : null;
      }
      const plain = simpleBinderNames(lhs);
      return plain.length ? { names: plain, type: null, node } : null;
    }
  }
  return null;
}

function peelType(type) {
  const C = Lean.classes;
  let current = type;
  const seen = new Set();
  while (current && typeof current === 'object' && !seen.has(current)) {
    seen.add(current);
    const peeled = current.peelGroup?.();
    if (peeled && peeled !== current) {
      current = peeled;
      continue;
    }
    // A newline after `:` wraps the continued type in `LeanStatements`.
    if (current instanceof C.LeanStatements) {
      const parts = (current.args || []).filter((arg) =>
        !(arg instanceof C.LeanCaret) && !arg?.is_comment?.());
      if (parts.length === 1) {
        current = parts[0];
        continue;
      }
    }
    break;
  }
  return current;
}

function isFunctionType(type) {
  const C = Lean.classes;
  const peeled = peelType(type);
  if (peeled instanceof C.Lean_forall) return true;
  if (!(peeled instanceof C.Lean_rightarrow)) return false;
  // `→ₗ` / `→ₐ` are bundled maps, not plain function types.  Do not invent a
  // `Function.member` projection for them without elaboration evidence.
  return !peeled.subscript && !peeled.modifier;
}

function containsAncestor(node, ancestor) {
  for (let p = node; p; p = p.parent) if (p === ancestor) return true;
  return false;
}

function topLevelChild(root, node) {
  let child = node;
  for (let p = node?.parent; p && p !== root; p = p.parent) child = p;
  return child?.parent === root ? child : null;
}

/**
 * Collect declaration-signature binders.  Only the declaration-name/binder
 * side of its result colon is traversed; the RHS of each binder colon is type
 * syntax and nested `∀ x : T, …` binders must not leak into the whole decl.
 */
function declarationBinders(declaration, order, targetOrder, target, receiver) {
  const C = Lean.classes;
  const assignment = declaration?.assignment;
  if (!assignment) return [];
  let signature = assignment;
  if (assignment instanceof C.LeanAssign) signature = assignment.lhs;
  if (!signature) return [];
  const root = signature instanceof C.LeanColon ? signature.lhs : signature;
  const binders = [];

  const visit = (node) => {
    if (!node || typeof node !== 'object') return;
    if (node instanceof C.LeanColon) {
      const binder = binderFromColon(node);
      if (binder) binders.push(binder);
      return;
    }
    for (const child of node.args || []) visit(child);
  };
  visit(root);

  return binders.filter((binder) => {
    if (!binder.names.includes(receiver)) return false;
    if ((order.get(binder.node) ?? -1) >= targetOrder) return false;
    // The name introduced by `(θ : T)` does not scope over its own type.
    if (binder.type && containsAncestor(target, binder.type)) return false;
    return true;
  });
}

function variableGroups(command) {
  const groups = [];
  const visit = (node) => {
    if (!node || typeof node !== 'object') return;
    const C = Lean.classes;
    if (node instanceof C.LeanParenthesis || node instanceof C.LeanBrace || node instanceof C.LeanBracket) {
      const inner = node.arg;
      if (inner instanceof C.LeanColon) {
        const binder = binderFromColon(inner);
        if (binder) groups.push(binder);
        return;
      }
      // `variable (u v)` without a type still introduces local names.
      const names = simpleBinderNames(inner);
      if (names.length) groups.push({ names, type: null, node: inner });
    }
    for (const child of node.args || []) visit(child);
  };
  for (let i = 1; i < (command.args || []).length; i++) visit(command.args[i]);
  return groups;
}

function activeVariableBinders(root, target, order, targetOrder) {
  const C = Lean.classes;
  const top = topLevelChild(root, target);
  const topIndex = top ? root.args.indexOf(top) : -1;
  if (topIndex < 0) return [];
  const frames = [];
  const found = [];

  for (let i = 0; i < topIndex; i++) {
    const node = root.args[i];
    if (!node || typeof node !== 'object') continue;
    if (node instanceof C.LeanScopedBlock) {
      frames.push({ node });
      continue;
    }
    if (node instanceof C.Lean_end) {
      frames.pop();
      continue;
    }
    if (commandHead(node) !== 'variable') continue;
    const localIn = (node.args || []).some((arg) =>
      arg instanceof C.LeanToken && arg.text === 'in');
    for (const binder of variableGroups(node)) {
      if ((order.get(binder.node) ?? -1) >= targetOrder) continue;
      found.push({
        ...binder,
        // `variable (θ : T) in lemma …` scopes only over the next command.
        localTo: localIn ? i + 1 : null,
        // Keep the actual section identities: after `end`, a variable declared
        // in that section must not leak into later top-level declarations.
        frames: [...frames],
        depth: frames.length,
        order: order.get(binder.node) ?? i,
      });
    }
  }
  const active = new Set(frames);
  return found.filter((binder) =>
    (binder.localTo == null || binder.localTo === topIndex) &&
    binder.frames.every((frame) => active.has(frame)));
}

function indexPreorder(root) {
  const order = new WeakMap();
  let index = 0;
  const stack = [root];
  while (stack.length) {
    const node = stack.pop();
    if (!node || typeof node !== 'object') continue;
    order.set(node, index++);
    const args = node.args || [];
    for (let i = args.length - 1; i >= 0; i--) stack.push(args[i]);
  }
  return order;
}

/** Source positions on the requested line that are not comments or strings. */
function codePositionsOnLine(prefix, targetLine) {
  const code = new Set();
  let line = 1;
  let blockDepth = 0;
  let inString = false;
  let escapedString = false;

  for (let i = 0; i < prefix.length; i++) {
    const ch = prefix[i];
    const next = prefix[i + 1];
    if (ch === '\n') {
      line++;
      inString = false;
      continue;
    }
    if (line > targetLine) break;

    if (blockDepth > 0) {
      if (ch === '/' && next === '-') {
        blockDepth++;
        i++;
      } else if (ch === '-' && next === '/') {
        blockDepth--;
        i++;
      }
      continue;
    }
    if (inString) {
      if (escapedString) escapedString = false;
      else if (ch === '\\') escapedString = true;
      else if (ch === '"') inString = false;
      continue;
    }
    if (ch === '-' && next === '-') {
      while (i + 1 < prefix.length && prefix[i + 1] !== '\n') i++;
      continue;
    }
    if (ch === '/' && next === '-') {
      blockDepth = 1;
      i++;
      continue;
    }
    if (ch === '"') {
      inString = true;
      continue;
    }
    if (line === targetLine) code.add(i);
  }
  return code;
}

function findPropertyCandidates(root, parsedName, position) {
  const C = Lean.classes;
  const { receiver, member } = parsedName;
  const lineText = position.sourceLines[position.line - 1] ?? '';
  const escaped = `${receiver}.${member}`;
  const lineStart = position.sourcePrefix.lastIndexOf('\n', position.sourcePrefix.length - 2) + 1;
  const code = codePositionsOnLine(position.sourcePrefix, position.line);
  const starts = [];
  let at = lineText.indexOf(escaped);
  while (at >= 0) {
    // Keep `xθ.foo`, `θ.foobar`, `θ.foo.bar`, and `Long.θ.foo` from matching
    // only a substring of one longer identifier/projection chain.
    const before = at > 0 ? lineText[at - 1] : '';
    const afterIndex = at + escaped.length;
    const after = lineText[afterIndex] || '';
    const identContinue = (ch) => ch && /[\p{L}\p{N}_']/u.test(ch);
    const isCode = code.has(lineStart + at) && code.has(lineStart + at + escaped.length - 1);
    if (isCode && !identContinue(before) && !identContinue(after) && before !== '.' && after !== '.') {
      starts.push(at);
    }
    at = lineText.indexOf(escaped, at + escaped.length);
  }

  let occurrence = 0;
  if (position.column != null) {
    occurrence = starts.findIndex((start) => {
      const end = start + escaped.length; // exclusive zero-based == last 1-based column
      // Match the client's identifierAt: a caret immediately after the name
      // still counts as being on it.
      return position.column >= start + 1 && position.column <= end + 1;
    });
    if (occurrence < 0) return [];
  } else if (starts.length !== 1) {
    return [];
  }

  const properties = [];
  const seen = new Set();
  const walk = (node) => {
    if (!node || typeof node !== 'object' || seen.has(node)) return;
    seen.add(node);
    if (
      node instanceof C.LeanProperty &&
      node.lhs instanceof C.LeanToken && node.lhs.text === receiver &&
      node.rhs instanceof C.LeanToken && node.rhs.text === member &&
      node.lhs.line === position.line && node.rhs.line === position.line &&
      // `θ.rotaryOn.bar`: the nested projection is not the requested endpoint.
      !(node.parent instanceof C.LeanProperty && node.parent.lhs === node)
    ) {
      properties.push(node);
    }
    for (const child of node.args || []) walk(child);
  };
  walk(root);
  // A degraded/partial AST may omit occurrences.  Never guess which same-line
  // property the caret belongs to in that case.
  if (properties.length !== starts.length) return [];
  const property = properties[occurrence];
  return property ? [property] : [];
}

function matchingBinder(binders, receiver) {
  for (let i = binders.length - 1; i >= 0; i--) {
    if (binders[i].names.includes(receiver)) return binders[i];
  }
  return null;
}

/**
 * Resolve one exact `receiver.member` use in already parsed source.
 * Exported for focused tests; returns a non-ok analysis instead of throwing.
 */
export function analyzeLocalFieldReceiver(source, options = {}) {
  const parsedName = /^([^.]+)\.([^.]+)$/u.exec(String(options.name ?? ''));
  if (!parsedName) return { ok: false, reason: 'not-single-dot' };
  const receiver = parsedName[1];
  const member = parsedName[2];
  if (!RECEIVER_FIELD_RE.test(`${receiver}.${member}`)) return { ok: false, reason: 'invalid-name' };
  const pos = queryPosition(options.line, options.column);
  if (!pos) return { ok: false, reason: 'invalid-position' };
  pos.sourceLines = String(source).split('\n');
  const prefix = sourcePrefixThroughLine(source, pos.line);
  if (prefix == null) return { ok: false, reason: 'line-out-of-range' };
  pos.sourcePrefix = prefix;

  let root;
  try {
    root = compile(prefix);
  } catch {
    return { ok: false, reason: 'parse-failed' };
  }
  const order = indexPreorder(root);
  const target = findPropertyCandidates(root, { receiver, member }, pos)[0];
  if (!target) return { ok: false, reason: 'property-not-found' };
  const targetOrder = order.get(target) ?? 0;

  // Walk outward.  The first matching name is the nearest lexical binding;
  // even an untyped/non-function result is definitive and blocks outer names.
  let child = target;
  for (let p = target.parent; p; p = p.parent) {
    const C = Lean.classes;

    // `fun θ : T ↦ body` / `fun θ => body`.
    if (
      (p instanceof C.Lean_mapsto || p instanceof C.LeanRightarrow) &&
      child === p.rhs && (order.get(p.lhs) ?? -1) < targetOrder
    ) {
      const lhs = p.lhs;
      const binder = lhs instanceof C.LeanColon
        ? binderFromColon(lhs)
        : (simpleBinderNames(lhs).length
            ? { names: simpleBinderNames(lhs), type: null, node: lhs }
            : null);
      if (binder?.names.includes(receiver)) return resultForBinder(binder, member);
    }

    // `∀ θ : T, body`, big-operator binders, etc.
    if (
      p.bound && p.scope && containsAncestor(child, p.scope) &&
      (order.get(p.bound) ?? -1) < targetOrder
    ) {
      const bound = p.bound;
      const binders = [];
      if (bound instanceof C.LeanColon) {
        const binder = binderFromColon(bound);
        if (binder) binders.push(binder);
      } else {
        const names = simpleBinderNames(bound);
        if (names.length) binders.push({ names, type: null, node: bound });
      }
      const found = matchingBinder(binders, receiver);
      if (found) return resultForBinder(found, member);
    }

    // Term-mode `let θ := v; body`: only the continuation is in scope.
    if (
      p instanceof C.LeanLet && p.args[1] && child === p.args[1] &&
      (order.get(p.args[0]) ?? -1) < targetOrder
    ) {
      const binder = binderFromLocalDeclaration(p);
      if (binder?.names.includes(receiver)) return resultForBinder(binder, member);
    }

    // Prior direct let/have siblings bind subsequent statements in this block.
    const siblings = p.args || [];
    const childIndex = siblings.indexOf(child);
    if (childIndex > 0) {
      for (let i = childIndex - 1; i >= 0; i--) {
        const previous = siblings[i];
        if (!(previous instanceof C.LeanLet)) continue;
        const binder = binderFromLocalDeclaration(previous);
        if (binder?.names.includes(receiver)) return resultForBinder(binder, member);
      }
    }

    // All explicit declaration parameters scope over the result and value,
    // except parameters written after this use or inside its own type.
    if (p instanceof C.LeanDef) {
      const found = matchingBinder(declarationBinders(p, order, targetOrder, target, receiver), receiver);
      if (found) return resultForBinder(found, member);
    }

    child = p;
  }

  const variables = activeVariableBinders(root, target, order, targetOrder)
    .filter((binder) => binder.names.includes(receiver))
    .sort((a, b) => (a.depth - b.depth) || (a.order - b.order));
  const variable = variables.at(-1);
  if (variable) return resultForBinder(variable, member);
  return { ok: false, reason: 'no-local-binding' };
}

function resultForBinder(binder, member) {
  if (!isFunctionType(binder.type)) {
    return { ok: false, reason: binder.type ? 'not-function' : 'untyped-binding' };
  }
  return { ok: true, resolvedName: `Function.${member}` };
}

/** Read a request's repo-relative file and analyze the exact use site. */
export async function resolveLocalFieldDefinition(options = {}) {
  const pathName = String(options.path ?? '');
  if (!pathName) return null;
  if (!queryPosition(options.line, options.column)) return null;
  const source = await readRepoLeanSource(pathName);
  if (source == null) return null;
  const result = analyzeLocalFieldReceiver(source, options);
  return result.ok ? result : null;
}
