/**
 * `LeanModule::render2vue` / `merge_proof` — implementation lives in `server/parser/lean.js`.
 */

import '../../client/js/py.js';
import { compile, LeanModule } from '../parser/lean.js';
import { runEcho2Vue } from './echo2vue.js';

export function mergeProof(proof, echo, syntax = {}) {
    return LeanModule.merge_proof(proof, echo, syntax);
}

export function render2vue(mod, echo, modify = null, syntax = {}, opts = {}) {
    return mod.render2vue(echo, modify, syntax, opts);
}

/**
 * @param {string} source
 * @param {boolean} [echo]
 * @param {{ proof?: boolean }} [opts] `proof: false` leaves each lemma's `proof` null.
 */
export function render2vueFromSource(source, echo = false, opts = {}) {
    const tree = compile(source);
    if (!(tree instanceof LeanModule)) throw new Error('compile() root must be LeanModule');
    const modify = { value: false };
    const syntax = {};
    return tree.render2vue(echo, modify, syntax, opts);
}

/**
 * `request/echo`: compile the source and return the render payload.
 * Requires `leanAbsPath` (absolute path to the `.lean` file) for `*.echo.lean` and `lake env lean`.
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
    return runEcho2Vue(tree, leanAbsPath, { module: moduleName });
}
