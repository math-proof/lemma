/**
 * Moved to `scripts/lint/` (rule `open-section`); kept as a thin compatibility layer.
 */
import { blankLeanComments, prepare } from '../lint/scan.js';
import { scanImportsAndOpens as scan } from '../lint/headerRules.js';
import { lintLean } from '../lint/index.js';

export { blankLeanComments };

/** @param {string} source */
export function scanImportsAndOpens(source) {
    const { imports, opened, scoped } = scan(prepare(source));
    return { imports, opened, scoped };
}

/**
 * @param {string} source
 * @param {{ sections?: Iterable<string> }} [opts]
 */
export function sectionOpenWarnings(source, opts = {}) {
    return lintLean(source, { ...opts, rules: ['open-section'] });
}
