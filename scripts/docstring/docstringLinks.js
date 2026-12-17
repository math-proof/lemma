import mysql from 'mysql2/promise';
import { getMysqlConfig } from '../../server/lean/fetchLemmaMysql.js';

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

function moduleLinkMessage(module) {
    return 'raw module path ' + JSON.stringify(module) + '. Use [latex/semantic label](?lemma=' + module + ')';
}

/** Longest known module prefix of a dotted token; empty when none is indexed. */
function knownModulePrefix(token, modules) {
    let module = token.replace(/\.+$/, '');
    while (module && !modules.has(module)) {
        const dot = module.lastIndexOf('.');
        module = dot < 0 ? '' : module.slice(0, dot);
    }
    return module;
}

export function docstringFindings(text, modules, checkRaw = true) {
    const findings = [];
    const masked = text.split('');
    const mask = (start, end) => masked.fill(' ', start, end);
    // Math delimiters are not module paths. Backticks are: a path written in
    // code font is still a module path and is scanned on its own below.
    for (const span of text.matchAll(/\\\([\s\S]*?\\\)|\\\[[\s\S]*?\\\]/g))
        mask(span.index, span.index + span[0].length);
    const linkRanges = [];
    const brackets = [];
    let prose = masked.join('');
    for (let i = 0; i < prose.length; i++) {
        if (prose[i] === '[') brackets.push(i);
        if (prose[i] !== ']' || !brackets.length) continue;
        const start = brackets.pop();
        const link = /^\(\?lemma=([^\s)]*)\)/.exec(prose.slice(i + 1));
        if (!link) continue;
        if (!resolvesModule(link[1], modules))
            findings.push(['docstring-link-dangling', i + 2, 'unknown module ' + JSON.stringify(link[1])]);
        if (checkRaw) {
            // The destination may carry the module path; the visible label may not.
            // `[Matrix.X](?lemma=Matrix.X)` is just as raw as bare `Matrix.X`, and
            // masking the whole link below would otherwise hide it. Scan tokens so
            // `[see Matrix.X]` and code-formatted labels are caught too.
            const labelStart = start + 1;
            const label = prose.slice(labelStart, i);
            for (const token of label.matchAll(/[A-Za-z0-9_'.]+/g)) {
                const module = knownModulePrefix(token[0], modules);
                if (module)
                    findings.push(['docstring-module-link', labelStart + token.index, moduleLinkMessage(module)]);
            }
        }
        const end = i + 1 + link[0].length;
        linkRanges.push([start, end]);
        mask(start, end);
        i += link[0].length;
    }
    const backtickSpans = [...text.matchAll(/(`+)([\s\S]*?)\1/g)];
    for (const span of backtickSpans) mask(span.index, span.index + span[0].length);
    if (checkRaw) {
        prose = masked.join('');
        for (const token of prose.matchAll(/[A-Za-z0-9_'.]+/g)) {
            const module = knownModulePrefix(token[0], modules);
            if (module) findings.push(['docstring-module-link', token.index, moduleLinkMessage(module)]);
        }
        for (const span of backtickSpans) {
            const start = span.index;
            const end = start + span[0].length;
            // `[module](?lemma=module)` is already a link, even inside backticks.
            if (linkRanges.some(([from, to]) => start >= from && end <= to)) continue;
            const body = span[2];
            const module = body.trim().replace(/\.+$/, '');
            if (!module || !modules.has(module)) continue;
            const at = start + span[1].length + (body.length - body.trimStart().length);
            findings.push(['docstring-module-link', at, moduleLinkMessage(module)]);
        }
    }
    return findings;
}

async function connectMysql() {
    const config = getMysqlConfig();
    if (config) return mysql.createConnection(config);
    const host = (process.env.MYSQL_HOST || '127.0.0.1').trim();
    const port = Number(process.env.MYSQL_PORT || 3306);
    const database = 'axiom';
    const candidates = [
        { host, port, database, user: process.env.USER || process.env.USERNAME || 'prod' },
        { host, port, database, user: 'prod', password: 'prod' },
        { host, port, database, user: 'user', password: 'user' },
    ];
    let lastError;
    for (const cfg of candidates) {
        try {
            return await mysql.createConnection({ ...cfg, charset: 'utf8mb4', connectTimeout: 3000 });
        } catch (error) {
            lastError = error;
        }
    }
    throw lastError;
}

export async function collectDocstringLinkWarnings(source) {
    const docs = [...source.matchAll(/"(?:\\.|[^"\\])*"|--[^\n]*|\/-(?:[\s\S]*?)-\//g)]
        .filter(token => token[0].startsWith('/--'));
    if (!docs.length) return [];
    const db = await connectMysql();
    try {
        const warnings = [];
        for (const token of docs) {
            // A module reference in *any* docstring must be a `?lemma=` link, not
            // only in the attribute docstring attached to `@[path] … lemma main`.
            const { findings } = await checkDocstringLinksMysql(token[0].slice(3, -2), db, true);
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
