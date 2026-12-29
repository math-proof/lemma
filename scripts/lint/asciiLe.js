import { Lean } from '../../server/parser/lean.js';

export const asciiLeRule = 'ascii-le';
export const asciiLeMessage = 'write `≤` instead of `<=` for a comparison';

export function isAsciiComparison(node) {
    if (!node.isAscii || !(node instanceof Lean.classes.Lean_le)) return false;
    // Only the category's expected-type separator is syntax. Comparisons
    // anywhere below a rule arm are ordinary terms.
    const colon = node.parent;
    return !(colon instanceof Lean.classes.LeanColon && colon.rhs === node &&
        colon.parent?.parent instanceof Lean.classes.LeanElabRules);
}

export function comparisonWarnings(node, warnings) {
    for (const child of node.traverse()) {
        if (isAsciiComparison(child))
            warnings.push(`warning:${child.line}: [${asciiLeRule}] ${asciiLeMessage}`);
    }
}
