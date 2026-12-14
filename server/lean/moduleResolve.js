/** Naming helpers and redirects for generated lemma modules. */
import { fileExists, isValidModuleName, moduleToLeanPath } from './modulePath.js';

/** @param {string} op */
export function isInfixOperator(op) {
  // ae is almost-everywhere equality; @[comm] swaps sides around it like eq.
  return ['eq', 'ae', 'is', 'as', 'ne', 'lt', 'le', 'gt', 'ge', 'in', 'ou', 'et'].includes(op);
}

/**
 * Drop plural `S` after removing `SEq`: `([A-Z][a-z]+)S(?![a-z])`.
 * `PermuteS__Neg` → `Permute__Neg`; `PermuteSign` unchanged.
 * @param {string} name
 */
export function dropSEqPluralS(name) {
  return String(name).replace(/([A-Z][a-z]+)S(?![a-z])/g, '$1');
}

/** @param {string} s0 @param {string} s */
function transformExpr(s0, s) {
  if (s0 === '_') return s;
  if (/^[A-Z]$/.test(s0)) {
    if (/^[a-zA-Z0-9'!₀-₉]+?S/.test(s)) {
      return s0 + s;
    }
  }
  return `_${s0}${s}`;
}

/** @param {string} s */
export function transformPrefix(s) {
  let m = s.match(/^(Eq|Ne|Or)(.)(.*)$/);
  if (m) {
    const [, prefix, s2, rest] = m;
    return prefix + transformExpr(s2, rest);
  }
  m = s.match(/^([SH]Eq)(.)(.*)$/) || s.match(/^(Iff|And)(.)(.*)$/);
  if (m) {
    const [, prefix, s3, rest] = m;
    return prefix + transformExpr(s3, rest);
  }
  m = s.match(/^(L|G)(t|e)(.)(.*)$/);
  if (m) {
    const [, s0, s1, s2, rest] = m;
    const newS0 = s0 === 'L' ? 'G' : 'L';
    return newS0 + s1 + transformExpr(s2, rest);
  }
  m = s.match(/^(L|G)(t|e)$/);
  if (m) {
    const [, s0, s1] = m;
    const newS0 = s0 === 'L' ? 'G' : 'L';
    return newS0 + s1;
  }
  // `NotLt` → `NotGt`, `NotLe` → `NotGe`, `NotGt` → `NotLt`, `NotGe` → `NotLe`.
  m = s.match(/^Not(.+)$/);
  if (m) return 'Not' + transformPrefix(m[1]);
  // `All_Gt` → `All_Lt`, `All_Le` → `All_Ge`, `All_Lt` → `All_Gt`, `All_Ge` → `All_Le`.
  m = s.match(/^All_(.+)$/);
  if (m) return 'All_' + transformPrefix(m[1]);
  return s;
}

/**
 * @param {string[]} list
 * @param {string | null} [sectionIn]
 * @returns {[string, string[][]]}
 */
export function parseInfixSegments(list, sectionIn = null) {
  let section = sectionIn;
  let rest = list;
  if (!section) {
    section = list[0];
    rest = list.slice(1);
  }
  const n = rest.length;
  if (n === 0) return [section, []];
  if (n === 1) return [section, [[rest[0]]]];

  /** @type {string[][]} */
  const result = [];
  let i = 0;
  while (i < n) {
    if (i + 2 >= n) {
      for (; i < n; i++) result.push([rest[i]]);
      break;
    }
    const x = rest[i];
    const op = rest[i + 1];
    const y = rest[i + 2];
    if (isInfixOperator(op)) {
      result.push([x, op, y]);
      i += 3;
    } else {
      result.push([x]);
      ++i;
    }
  }
  return [section, result];
}

/** @param {string | string[]} token */
export function Not(token) {
  if (typeof token === 'string') {
    if (token.startsWith('Not')) return token.slice(3);
    if (token.startsWith('Eq')) return `Ne${token.slice(2)}`;
    if (token.startsWith('Ne')) return `Eq${token.slice(2)}`;
    return `Not${token}`;
  }
  if (Array.isArray(token)) {
    if (token.length === 1) return [Not(token[0])];
    if (token.length === 3 && isInfixOperator(token[1])) {
      let [left, op, right] = token;
      switch (op) {
        case 'eq':
          op = 'ne';
          break;
        case 'ne':
          op = 'eq';
          break;
        // case 'ge':
        //   op = 'lt';
        //   break;
        // case 'gt':
        //   op = 'le';
        //   break;
        // case 'le':
        //   op = 'gt';
        //   break;
        // case 'lt':
        //   op = 'ge';
        //   break;
        case 'ou':
          return [Not(left), Not(right)];
      }
      return [left, op, right];
    }
    return token;
  }
  return token;
}

/**
 * Dotted module from `parseInfixSegments` rows.
 * @param {(string | string[])[]} segment
 * @param {string | null} [section]
 */
export function tokensToModule(segment, section) {
  const body = segment
    .map((t) => (Array.isArray(t) ? t.join('.') : String(t)))
    .join('.');
  return section ? `${section}.${body}` : body;
}

function validLemmaModule(module) {
  return isValidModuleName(module) && !module.includes('..') && !module.endsWith('.');
}

export function hasLemmaSource(module) {
  return validLemmaModule(module) && fileExists(moduleToLeanPath(module));
}

/** Read recorded generated paths without making the naming helpers load MySQL. */
export async function lookupLemmaPaths(modules) {
  if (modules.length === 0) return new Map();
  const { fetchLemmaPathsFromMysql } = await import('./fetchLemmaMysql.js');
  return fetchLemmaPathsFromMysql(modules);
}

/** Return a recorded canonical path only when it points to a source file. */
export function canonicalLemmaPath(module, paths) {
  const canonical = paths.get(module);
  return canonical !== module && hasLemmaSource(canonical) ? canonical : null;
}

/** Resolve a missing lemma page from metadata or an existing private lemma anchor. */
export async function resolveMissingModuleRedirect(moduleDot, lookupPaths = lookupLemmaPaths) {
  const module = String(moduleDot ?? '').trim().replaceAll('/', '.');
  if (!validLemmaModule(module) || hasLemmaSource(module)) return null;

  // The suffix is a declaration name, not a namespace: lowercase-initial Lean identifier
  // (`helper`, `rotary3d`, `rotary'2d`, `map_α`). `[a-z]+` alone misses digits/primes.
  const anchor = /^(.+)\.([\p{Ll}_][\p{L}\p{N}_']*)$/u.exec(module);
  const parent = anchor?.[1];
  const parentOnDisk = parent != null && hasLemmaSource(parent);
  const paths = await lookupPaths(parent && !parentOnDisk ? [module, parent] : [module]);
  const canonical = canonicalLemmaPath(module, paths);
  if (canonical) return canonical;

  if (!parent) return null;
  const base = parentOnDisk ? parent : canonicalLemmaPath(parent, paths);
  return base ? `${base}#${anchor[2]}` : null;
}

/**
 * Swaps the first infix relation in the parsed module (same rewrite as commutative `@[path, comm]` paths).
 * `imports` in MySQL may use either spelling; reverse hierarchy must match both.
 * @param {string} moduleDot
 * @returns {string | null} alternate dotted module, or null if not applicable / unchanged
 */
export function commutativeImportAlias(moduleDot) {
  const module = String(moduleDot).trim().replace(/\//g, '.');
  if (!module) return null;
  const tokens = module.split('.');
  const parsed = parseInfixSegments(tokens);
  const section = parsed[0];
  /** @type {string[][]} */
  const segment = parsed[1].map((row) => [...row]);
  const first = segment[0];
  if (!first || first.length !== 3 || !isInfixOperator(first[1])) return null;
  const segment_ = segment.map((r) => [...r]);
  segment_[0] = [first[2], first[1], first[0]];
  const swapped = tokensToModule(segment_, section);
  return swapped === module ? null : swapped;
}
