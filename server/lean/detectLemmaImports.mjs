/**
 * Detect lemma imports from source text:
 * - qualified: `Section.Name1…` → add `Lemma.<resolved>` imports;
 * - same pass strips `Section.` prefixes (line 163) from a scratch copy for the next step;
 * - unqualified: chains not starting with a section (e.g. `SEq.of.SEqDataS.Eq` under `open Tensor`)
 *   → try `Lemma.<section>.<chain>` for each top-level `Lemma/` folder.
 */
import { canonicalLemmaPath, hasLemmaSource, lookupLemmaPaths } from './moduleResolve.mjs';

/** Token tail used when scanning a name. */
const TERM =
  "(?:[A-Z][\\w'!₀-₉]*|(?:of|is|et|ou|to|eq|ne|gt|lt|ge|le|in|as|dvd|sub|sup)(?=\\.))";

/**
 * @param {string} name top-level `Lemma/` directory name
 */
function sectionRegexFragment(name) {
  switch (name) {
    case 'List':
      return 'List(?!\\.Vector)';
    case 'Finset':
      return 'Finset(?!\\.Nonempty)';
    case 'Tensor':
      return 'Tensor(?!\\.T\\b)';
    case 'Hyperreal':
      return 'Hyperreal(?!\\.Infinite(?:Pos|Neg)?(?!\\.)\\b)';
    default:
      return name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  }
}

/**
 * @param {string[]} sections from `listLemmaTopLevelDirs()`
 */
function buildSectionRegex(sections) {
  const inner = sections.map(sectionRegexFragment).join('|');
  return `(?:${inner})(?=[\\.][A-Z])`;
}

/**
 * Skip adding an import when `Lemma.<section>.<lemmaName>` is already present.
 * @param {string[]} imports `Lemma.*` strings
 * @param {string} lemmaName first capture from the unqualified regex (dotted chain)
 */
function importAlreadyCoversLemmaName(imports, lemmaName) {
  const escaped = lemmaName.replace(/\\/g, '\\\\').replace(/\./g, '\\.');
  const re = new RegExp(`^Lemma\\.\\w+\\.${escaped}$`);
  return imports.some((imp) => re.test(imp));
}

/**
 * @param {string} text imply + proof lines
 * @param {string[]} sections `listLemmaTopLevelDirs()`
 * @param {string[]} [existingImports] imports already present
 * @returns {Promise<{ imports: string[]; sectionsFound: string[] }>} `Lemma.*` to merge, plus section roots
 */
export async function detectLemmaImportsFromScanText(text, sections, existingImports = [], lookupPaths = lookupLemmaPaths) {
  if (!text || !sections.length) return { imports: [], sectionsFound: [] };
  const existing = (existingImports ?? []).map(String);
  const sectionRe = buildSectionRegex(sections);
  const suffix = "(?:\\.[a-z_][\\w'!₀-₉]*)*";
  const re = new RegExp(`\\b(${sectionRe})((?:\\.${TERM})+)(${suffix})\\b`, 'gu');
  const qualified = [...text.matchAll(re)];
  const stripSectionPrefix = new RegExp(`\\b(?<!@)(${sectionRe})\\.(?=${TERM})`, 'gu');
  const forUnqual = text.replace(stripSectionPrefix, '');
  const unqualRe = new RegExp(
    `\\b(?!${sectionRe})(${TERM}(?:\\.${TERM})*)(${suffix})(?=\\b[^.]|$)`,
    'gu'
  );
  const unqualified = [...forUnqual.matchAll(unqualRe)].filter(([, name, tail]) =>
    tail !== '.symm' || name !== 'Eq'
  );
  const onDisk = new Map();
  const missing = new Set();
  const collect = (base, tail) => {
    for (const module of tail ? [base + tail, base] : [base]) {
      if (onDisk.has(module)) continue;
      const exists = hasLemmaSource(module);
      onDisk.set(module, exists);
      if (!exists) missing.add(module);
    }
  };
  for (const [, section, name, tail] of qualified) collect(section + name, tail);
  for (const [, name, tail] of unqualified) {
    for (const section of sections) collect(`${section}.${name}`, tail);
  }
  const paths = await lookupPaths([...missing]);
  const resolve = (base, tail) => {
    for (const module of tail ? [base + tail, base] : [base]) {
      const resolved = onDisk.get(module) ? module : canonicalLemmaPath(module, paths);
      if (resolved) return resolved;
    }
    return null;
  };
  /** @type {Map<string, string>} */
  const byKey = new Map();
  /** @type {Set<string>} */
  const sectionsFound = new Set();
  for (const [, section, name, tail] of qualified) {
    const resolved = resolve(section + name, tail);
    if (resolved) {
      byKey.set(resolved, `Lemma.${resolved}`);
      sectionsFound.add(section);
    }
  }
  const importsSoFarFor = () => [...new Set([...existing, ...byKey.values()])];

  for (const [, lemmaName, tail] of unqualified) {
    const importsSoFar = importsSoFarFor();
    if (importAlreadyCoversLemmaName(importsSoFar, lemmaName)) continue;

    /** @type {{ hit: boolean; section: string; resolved: string; lemmaImport: string }[]} */
    const exists = [];
    for (const section of sections) {
      const dotted = `${section}.${lemmaName}`;
      const resolved = resolve(dotted, tail);
      if (resolved) {
        const lemmaImport = `Lemma.${resolved}`;
        exists.push({
          hit: importsSoFar.includes(lemmaImport),
          section,
          resolved,
          lemmaImport,
        });
      }
    }
    if (!exists.length) continue;

    const firstHit = exists.find((e) => e.hit);
    if (firstHit) {
      sectionsFound.add(firstHit.section);
      continue;
    }

    const pick = exists[0];
    byKey.set(pick.resolved, pick.lemmaImport);
    sectionsFound.add(pick.section);
  }

  return { imports: [...byKey.values()], sectionsFound: [...sectionsFound] };
}

/**
 * Remove `Section.` when `Section` is a lemma package and the
 * next token matches `$term` (skip when `@` immediately precedes the section, e.g. attributes).
 * @param {string} text
 * @param {string[]} sections `listLemmaTopLevelDirs()`
 */
export function stripOpenSectionQualifiers(text, sections) {
  if (!text || !sections.length) return text;
  const sectionRe = buildSectionRegex(sections);
  const re = new RegExp(`\\b(?<!@)(${sectionRe})\\.(?=${TERM})`, 'gu');
  return text.replace(re, '');
}
