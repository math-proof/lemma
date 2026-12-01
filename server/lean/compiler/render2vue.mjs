/**
 * `LeanModule::render2vue` / `merge_proof` — implementation lives in `server/parser/lean.mjs`.
 */

import '../../../client/js/py.js';
import { compile, LeanModule } from '../../../server/parser/lean.mjs';
import { runEcho2Vue } from '../echo2vue.mjs';
import { lintLeanFile } from '../lint/index.mjs';

export function mergeProof(proof, echo, syntax = {}) {
    return LeanModule.merge_proof(proof, echo, syntax);
}

export function render2vue(mod, echo, modify = null, syntax = {}) {
    return mod.render2vue(echo, modify, syntax);
}

/**
 * @param {string} source
 * @param {boolean} [echo]
 */
export function render2vueFromSource(source, echo = false) {
    const tree = compile(source);
    if (!(tree instanceof LeanModule)) throw new Error('compile() root must be LeanModule');
    const modify = { value: false };
    const syntax = {};
    return tree.render2vue(echo, modify, syntax);
}

/**
 * `request/echo`: compile the source and return the render payload.
 * Requires `leanAbsPath` (absolute path to the `.lean` file) for `*.echo.lean` and `lake env lean`.
 *
 * Lint warnings (the AGENTS.md style rules, see `../lint/index.mjs`, e.g. `[open-section] forget to open Random since …`)
 * go to `warning` (only set when non-empty), never to `error`: they neither fail `the Echo CLI` nor reach `meta`.
 *
 * @param {string} source
 * @param {{ module?: string, leanAbsPath: string }} options
 * @returns {Promise<Record<string, unknown>>}
 */
export async function echo2vueFromSource(source, options) {
    const { leanAbsPath, module: moduleName } = options || {};
    if (!leanAbsPath || typeof leanAbsPath !== 'string') {
        throw new Error('echo2vueFromSource requires options.leanAbsPath');
    }
    const tree = compile(source);
    if (!(tree instanceof LeanModule)) throw new Error('compile() root must be LeanModule');
    const code = await runEcho2Vue(tree, leanAbsPath, { module: moduleName });
    if (options.lint === false || code.error?.some(diagnostic => /^error(?:\(|$)/.test(diagnostic.type))) return code;
    try {
        const prior = Array.isArray(code.warning) ? code.warning : [];
        const warning = [...prior, ...await lintLeanFile(source, leanAbsPath)];
        if (warning.length) code.warning = warning;
        else delete code.warning;
    } catch (e) {
        console.warn('[lemmaLint]', e?.message || e);
    }
    return code;
}
