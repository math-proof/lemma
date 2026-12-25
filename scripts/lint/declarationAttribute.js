export const attributeRule = 'inline-declaration-attribute';

/** Use the last line of the decorator and the first token after it. */
export function inlineAttribute(node, name) {
    const attr = node.attribute;
    if (!attr || attr.line + attr.height - 1 !== node.firstToken()?.line) return;
    const label = name ? ` of \`${name}\`` : '';
    return { line: attr.line, message: `put \`${attr}\` on its own line above the declaration${label}` };
}

/** Path reports omit the warnings field for clean declarations. */
export function declarationWarnings(node, name, warnings = []) {
    const hit = inlineAttribute(node, name);
    if (hit) warnings.push(`warning:${hit.line}: [${attributeRule}] ${hit.message}`);
    return warnings.length ? { warnings } : {};
}

export function printPathWarnings(entries) {
    for (const entry of entries)
        for (const warning of entry.warnings ?? []) console.warn(warning);
}
