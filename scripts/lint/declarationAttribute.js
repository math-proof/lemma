import { asciiLeRule, asciiLeMessage, isAsciiComparison } from './asciiLe.js';
import { binderMathNameMessage } from './signatureRules.js';

export const attributeRule = 'inline-declaration-attribute';

/** Use the last line of the decorator and the first token after it. */
export function inlineAttribute(node, name) {
    const attr = node.attribute;
    if (!attr || attr.line + attr.height - 1 !== node.firstToken()?.line) return;
    const label = name ? ` of \`${name}\`` : '';
    return { line: attr.line, message: `put \`${attr}\` on its own line above the declaration${label}` };
}

// Inspect only the binder list, excluding ascriptions in types and bodies.
function pathBinderWarnings(node, warnings) {
    const isDef = node.constructor.name === 'LeanDef';
    let head = node.assignment;
    while (['LeanAssign', 'LeanDeclarationEquations', 'LeanWhere', 'LeanColon', 'LeanExtends'].includes(head?.constructor.name))
        head = head.args[0];
    function usesName(name) {
        for (const part of node.traverse()) if (part.text === name) return true;
        return false;
    }
    function visit(group) {
        const kind = group?.constructor.name;
        if (['LeanArgsSpaceSeparated', 'LeanArgsIndented', 'LeanStatements', 'LeanArgsNewLineSeparated'].includes(kind)) {
            group.args.forEach(visit);
        } else if (kind === 'LeanParenthesis' || kind === 'LeanBrace') {
            const annotation = group.arg?.constructor.name === 'LeanAssign' ? group.arg.lhs : group.arg;
            if (annotation?.constructor.name !== 'LeanColon') return;
            const args = annotation.rhs?.args;
            const names = annotation.lhs.text ? [annotation.lhs] : annotation.lhs.args;
            for (const {text, line} of names) {
                if (!text) continue;
                const shape = text === 'shape' && args?.length === 2 && args[0]?.text === 'List' && ['Nat', 'ℕ'].includes(args[1]?.text);
                if (!isDef && !shape) continue;
                const message = binderMathNameMessage(text);
                if (!message) continue;
                let advice = '';
                if (shape) {
                    const replacement = kind === 'LeanBrace' ? `{s : ${annotation.rhs}}` : `(s : ${annotation.rhs})`;
                    advice = `. Consider \`${replacement}\``;
                } else if (text === 'dim' && !usesName('d')) {
                    advice = '. Consider `d` consistently in the binder, dependent types and body';
                }
                warnings.push(`warning:${line}: [binder-math-name] ${message}${advice}`);
            }
        }
    }
    visit(head);
}

/** Path reports omit the warnings field for clean declarations. */
export function declarationWarnings(node, name, warnings = []) {
    const hit = inlineAttribute(node, name);
    if (hit) warnings.push(`warning:${hit.line}: [${attributeRule}] ${hit.message}`);
    pathBinderWarnings(node, warnings);
    pathBodyWarnings(node, warnings);
    return warnings.length ? { warnings } : {};
}

export function pathBodyWarnings(node, warnings) {
    for (const arm of node.traverse()) {
        if (isAsciiComparison(arm))
            warnings.push(`warning:${arm.line}: [${asciiLeRule}] ${asciiLeMessage}`);
        if (arm.constructor.name !== 'LeanBar') continue;
        const body = arm.arg?.rhs;
        if (body?.constructor.name !== 'LeanDo') continue;
        // Only the first direct statement establishes the block indentation.
        const block = body.args[0];
        const first = block?.constructor.name === 'LeanStatements'
            ? block.args.find(n => n && !['LeanCaret', 'LeanLineComment', 'LeanBlockComment'].includes(n.constructor.name))
            : block;
        if (!first || first.line <= body.line) continue;
        const expected = arm.indent + 2;
        if (first.indent !== expected)
            warnings.push(`warning:${first.line}: [arm-do-indent] expected ${expected} spaces for the do block under the arm on line ${arm.line}, found ${first.indent}. Keep nested blocks and continuations relative to it.`);
    }
}

export function printPathWarnings(entries) {
    for (const entry of entries)
        for (const warning of entry.warnings ?? []) console.warn(warning);
}
