import mysql from 'mysql2/promise';
import { getMysqlConfig } from '../../server/lean/fetchLemmaMysql.mjs';

/**
 * A docstring may link an attribute-generated lemma (`<module>.<attr>`, e.g.
 * `Vector.Head.eq.Get_0.fin`) while `axiom.lemma` only indexes path modules.
 * Accept the target when its longest known module prefix is indexed; a target
 * with no known prefix is still reported as dangling.
 */
function resolvesModule(name, modules) {
    for (let candidate = name; candidate;) {
        if (modules.has(candidate)) return true;
        const dot = candidate.lastIndexOf('.');
        if (dot < 0) return false;
        candidate = candidate.slice(0, dot);
    }
    return false;
}

export function docstringFindings(text, modules, checkRaw = true) {
    const findings = [];
    const masked = text.split('');
    const mask = (start, end) => masked.fill(' ', start, end);
    for (const span of text.matchAll(/(`+)[\s\S]*?\1|\\\([\s\S]*?\\\)|\\\[[\s\S]*?\\\]/g))
        mask(span.index, span.index + span[0].length);
    const prose = masked.join('');
    const brackets = [];
    for (let i = 0; i < prose.length; i++) {
        if (prose[i] === '[') brackets.push(i);
        if (prose[i] !== ']' || !brackets.length) continue;
        const start = brackets.pop();
        const link = /^\(\?lemma=([^\s)]*)\)/.exec(prose.slice(i + 1));
        if (!link) continue;
        if (!resolvesModule(link[1], modules))
            findings.push(['docstring-link-dangling', i + 2, 'unknown module ' + JSON.stringify(link[1])]);
        mask(start, i + 1 + link[0].length);
        i += link[0].length;
    }
    if (checkRaw) {
        for (const token of masked.join('').matchAll(/[A-Za-z0-9_'.]+/g)) {
            let module = token[0].replace(/\.+$/, '');
            while (module && !modules.has(module)) {
                const dot = module.lastIndexOf('.');
                module = dot < 0 ? '' : module.slice(0, dot);
            }
            if (module) findings.push(['docstring-module-link', token.index,
                'raw module path ' + JSON.stringify(module) + '. Use [' + module + '](?lemma=' + module + ')']);
        }
    }
    return findings;
}

export async function collectDocstringLinkWarnings(source) {
    const docs = [...source.matchAll(/"(?:\\.|[^"\\])*"|--[^\n]*|\/-(?:[\s\S]*?)-\//g)]
        .filter(token => token[0].startsWith('/--'));
    const config = docs.length ? getMysqlConfig() : null;
    if (!config) return [];
    const db = await mysql.createConnection(config);
    try {
        const warnings = [];
        for (const token of docs) {
            const attachedToMain = /^\s*@\[\s*path\b[^\]]*\]\s*private\s+lemma\s+main\b/.test(
                source.slice(token.index + token[0].length));
            const { findings } = await checkDocstringLinksMysql(token[0].slice(3, -2), db, attachedToMain);
            for (const { rule, offset, message } of findings) {
                const before = source.slice(0, token.index + 3 + offset);
                warnings.push([rule, before.split('\n').length, before.length - before.lastIndexOf('\n'), message]);
            }
        }
        return warnings;
    } finally {
        await db.end();
    }
}

/**
 * Look up only names that could affect this docstring's warnings.
 * MySQL lookup can be 10–50× faster than rescanning the filesystem for each
 * docstring. The synthetic Lemma/Random benchmark measured about 50×.
 */
export async function checkDocstringLinksMysql(text, db, checkRaw = true) {
    const candidates = new Set();
    for (const token of text.matchAll(/[A-Za-z0-9_'.]+/g)) {
        let name = token[0].replace(/\.+$/, '');
        while (name) {
            candidates.add(name);
            const dot = name.lastIndexOf('.');
            name = dot < 0 ? '' : name.slice(0, dot);
        }
    }
    for (const link of text.matchAll(/\(\?lemma=([^\s)]*)\)/g))
        candidates.add(link[1]);
    const names = [...candidates];
    const modules = new Set();
    for (let offset = 0; offset < names.length; offset += 500) {
        const batch = names.slice(offset, offset + 500);
        const placeholders = batch.map(() => '?').join(', ');
        const [rows] = await db.execute('SELECT module FROM lemma WHERE module IN (' + placeholders + ')', batch);
        for (const row of rows) modules.add(row.module);
    }
    const findings = docstringFindings(text, modules, checkRaw).map(([rule, offset, message]) => ({ rule, offset, message }));
    return { violates: findings.length > 0, findings };
}
