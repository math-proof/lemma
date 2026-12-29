/**
 * File-level rules: `open` statements, attribute docstring table, `-- created on` / `-- updated on` dates.
 */
import fs from 'node:fs';
import path from 'node:path';
import { binderCommand, findTop, splitTop, publicSectionHeader, preambleCommand } from './scan.js';
import { parseAst } from './astRules.js';
import { Lean } from '../../server/parser/lean/base.js';

function localOpenBoundary(text) {
    return findTop(text, (s, i) => /\s/.test(s[i - 1] ?? '') && /^in(?:\s|$)/.test(s.slice(i)));
}

/**
 * Top-level `import` / `open` / `namespace` commands of a Lean file.
 * `opened`: names opened by a plain / selective open or a `namespace` (for `open-section`);
 * `openEntries` records individual names, and `openCommands` records complete commands.
 */
export function scanImportsAndOpens(P) {
    const { raw, code: lines } = P;
    const imports = [];
    const opened = new Set();
    const scoped = new Set();
    const namespaces = new Set();
    const openEntries = [];
    const openCommands = [];
    let blankGap = false;
    for (let i = 0; i < lines.length; i++) {
        const line = lines[i];
        if (!/^open\b/.test(line) && !/^\s*$/.test(raw[i])) blankGap = false;
        let m = /^(?:(?:public|private)\s+)?import\s+(\S+)/.exec(line);
        if (m) {
            imports.push({ module: m[1], line: i + 1, code: raw[i] });
            continue;
        }
        m = /^namespace\s+(\S+)/.exec(line);
        if (m) {
            const parts = m[1].split('.');
            for (let k = 1; k <= parts.length; k++) {
                opened.add(parts.slice(0, k).join('.'));
                namespaces.add(parts.slice(0, k).join('.'));
            }
            continue;
        }
        if (!/^open\b/.test(line)) continue;
        const line0 = i;
        // an `open` command may continue on indented lines
        let text = line.replace(/^open\b/, '');
        while (localOpenBoundary(text) < 0 && i + 1 < lines.length && /^\s+\S/.test(lines[i + 1])) text += ` ${lines[++i]}`;
        text = text.trim();
        let target = opened;
        const sc = /^scoped\b/.exec(text);
        if (sc) {
            target = scoped;
            text = text.slice(sc[0].length);
        }
        const boundary = localOpenBoundary(text);
        const isIn = boundary >= 0;
        if (isIn) text = text.slice(0, boundary);
        // entries in order, noting a selective `X (a b)` / `hiding` / `renaming` tail
        const tail = /\b(hiding|renaming)\b/.exec(text);
        const head = tail ? text.slice(0, tail.index) : text;
        const re = /([^\s()]+)(\s*\([^()]*\))?/g;
        const body = head.replace(/\bin\s*$/, ' ');
        const names = [];
        let selective = false;
        for (const e of body.matchAll(re)) {
            names.push(e[1]);
            selective ||= !!e[2];
            openEntries.push({ name: e[1], line: line0 + 1, selective: !!e[2], selection: e[2], scoped: !!sc, local: isIn, code: raw[line0] });
        }
        const kind = selective || isIn || tail ? 'other' : sc ? 'scoped' : 'plain';
        openCommands.push({ start: line0, kind, names, blankGap, modifier: tail?.[1], code: raw[line0] });
        blankGap = true;
        text = text
            .replace(/\([^()]*\)/g, ' ') // `open X (a b)`: X is opened (selected names only)
            .replace(/\b(hiding|renaming)\b.*$/, ' ') // `open X hiding a` / `open X renaming a → b`
            .replace(/\bin\s*$/, ' '); // `open X in` (applies to the next command — the lemma here)
        if (!isIn) for (const name of text.split(/\s+/)) if (name) target.add(name);
    }
    return { imports, opened, scoped, namespaces, openEntries, openCommands };
}

/**
 * `header-spacing`: in a `module` file the `module` header is immediately followed by its imports (no
 * blank line); the `module` line and the top-level `import` / `open` / `set_option` / `attribute`
 * commands form one contiguous preamble (no blank lines inside), then exactly two blank lines before
 * the rest of the file (`/--`, `@[…]`, `namespace`, the lemma, …).
 *
 * ```
 * module            -- no blank after it
 * public import …   -- contiguous
 * @[expose] public section  -- contiguous with the imports
 * open …            -- no blank between import and open
 *
 *                   -- exactly two blanks
 * /--
 * ```
 */
export function headerSpacing(ctx) {
    const { raw } = ctx.P;
    const isModuleFile = /^module\b/.test(raw[0]);
    let i = isModuleFile ? 1 : 0;
    let last = i - 1;
    let continuation = false;
    let warnedGap = false;
    for (; i < raw.length; i++) {
        const s = raw[i];
        if (continuation && /^\s+\S/.test(s)) {
            last = i;
            continue;
        }
        if (/^\s*$/.test(s)) {
            continuation = false;
            continue;
        }
        const beforePublicSection = publicSectionHeader.test(s);
        if (!beforePublicSection && !preambleCommand.test(s)) break;
        if (!warnedGap && last >= 0 && i > last + 1) {
            const afterModule = last === 0 && isModuleFile;
            ctx.warn(
                'header-spacing',
                last + 2,
                1,
                beforePublicSection
                    ? 'no blank line before `public section`. Keep the section and its attributes contiguous with the preamble'
                    : afterModule
                        ? 'no blank line after `module`: the `module` header and its imports are one contiguous preamble'
                        : 'no blank line between `import` / `open` / `set_option` / `attribute`; keep the preamble contiguous',
                afterModule || beforePublicSection ? { fix: { blankLines: 0 } } : {},
            );
            warnedGap = true;
        }
        last = i;
        continuation = true;
    }
    if (last < 0 || i === raw.length) return;
    const blanks = i - last - 1;
    if (blanks !== 2) {
        ctx.warn(
            'header-spacing',
            // module files point at the blank run (the fix's anchor); non-module output is unchanged
            isModuleFile ? last + 2 : last + 1,
            1,
            `exactly two blank lines after the preamble before the rest of the file (got ${blanks})`,
            isModuleFile ? { fix: { blankLines: 2, at: last + 2 } } : {},
        );
    }
}

/** Standalone module opens belong to the preamble. An initial anonymous
 * public section is part of that preamble, including public meta section. */
export function openHeader(ctx) {
    let depth = 0, body = false, sectionLine;
    for (const node of ctx.tree?.args ?? []) {
        const type = node?.constructor?.name;
        if (!type || ['LeanCaret', 'LeanLineComment', 'LeanBlockComment', 'LeanDocString', 'LeanImport'].includes(type)) continue;
        if (type === 'LeanToken' && node.text === 'module') continue;
        if (type === 'LeanEnd') {
            if (depth) depth--;
            else sectionLine = undefined;
            continue;
        }
        if (type === 'LeanSection' || type === 'LeanNamespace') {
            if (!body && !depth && !sectionLine && type === 'LeanSection' && /^public (?:meta )?section$/.test(String(node).trim()))
                sectionLine = node.line;
            else depth++;
            continue;
        }
        if (type === 'LeanOpen' && !node.local && !node.localCommand) {
            if (body && !depth)
                ctx.warn('open-header', node.line, 1, `module-level \`${String(node).trim()}\` belongs in the header` +
                    (sectionLine ? ` after the section on line ${sectionLine}` : ''));
            continue;
        }
        if (['LeanSetOption', 'LeanAttribute'].includes(type) && !node.localCommand) continue;
        body = true;
    }
}

/**
 * `attribute-header`: top-level `attribute` commands must sit in the header preamble
 * (`import` / `open` / `set_option` / `attribute` / `public section`). An `attribute`
 * after the first declaration is not captured in the stored MySQL `header` data.
 * A `--` comment immediately above the attribute becomes a trailing comment on it
 * when the command moves into the header. Uses the shared parse tree.
 */
export function attributeHeader(ctx) {
    if (!ctx.isLemmaFile) return;
    if (ctx.file && /\.echo\.lean$/.test(ctx.file)) return;
    if (!ctx.tree) return;
    const args = ctx.tree.args ?? [];
    const className = (node) => node?.constructor?.name ?? '';
    const isTrivia = (node) =>
        className(node) === 'LeanCaret' ||
        className(node) === 'LeanLineComment' ||
        className(node) === 'LeanBlockComment';
    const isHeaderNode = (node) => {
        const name = className(node);
        if (name === 'LeanImport') return true;
        if ((name === 'LeanOpen' || name === 'LeanSetOption' || name === 'LeanAttribute') && !node.local) return true;
        return name === 'LeanSection' && String(node.accessibility ?? '') === 'public';
    };
    let bodyStart = args.length;
    for (let i = 0; i < args.length; i++) {
        const node = args[i];
        if (!node) continue;
        if (i === 0 && className(node) === 'LeanToken' && node.text === 'module') continue;
        if (isTrivia(node) || isHeaderNode(node)) continue;
        bodyStart = i;
        break;
    }
    const commentText = (node) => {
        const text = String(node?.text ?? '').trim().replace(/^--\s?/, '');
        return text ? `-- ${text}` : '';
    };
    for (let i = bodyStart; i < args.length; i++) {
        const node = args[i];
        if (className(node) !== 'LeanAttribute' || node.local) continue;
        const command = String(node).trim().replace(/\s*\n\s*/g, ' ');
        const next = args[i + 1];
        let comment = className(next) === 'LeanLineComment' && next.line === node.line ? commentText(next) : '';
        if (!comment) {
            const preceding = [];
            let expectedLine = node.line - 1;
            for (let j = i - 1; j >= 0; j--) {
                const prev = args[j];
                if (!prev) continue;
                if (className(prev) !== 'LeanLineComment' || prev.line !== expectedLine) break;
                preceding.unshift(commentText(prev));
                expectedLine--;
            }
            comment = preceding.filter(Boolean).join(' ');
        }
        const suggested = comment ? `${command} ${comment}` : command;
        ctx.warn(
            'attribute-header',
            node.line,
            1,
            `move this \`attribute\` to the header section${comment ? ` as \`${suggested}\`` : ''}; otherwise it won't be stored in MySQL data`,
            { suggested },
        );
    }
}

/** `unicode-type-notation`: disallowed Unicode type notations; write the preferred form. */
export function unicodeTypeNotation(ctx) {
    const REPL = { 'ℝ≥0∞': 'ℝ₊', 'ℝ≥0': 'NNReal', 'ℚ≥0': 'NNRat', 'ℕ+': 'ℕ⁺' };
    for (const { line, col, text } of ctx.P.unicodeTypeNotations) {
        ctx.warn('unicode-type-notation', line, col, `\`${text}\` is not allowed; write \`${REPL[text]}\``);
    }
}

/** `open-section`: imported `Lemma.X.…` but `X` is not opened */
export function openSection(ctx) {
    const { imports, opened } = ctx.scan;
    const seen = new Set();
    for (const { module, line } of imports) {
        const parts = module.split('.');
        if (parts.length < 3 || parts[0] !== 'Lemma') continue;
        const section = parts[1];
        if (!ctx.sections.has(section) || opened.has(section) || seen.has(section)) continue;
        seen.add(section);
        ctx.warn('open-section', line, 1, `forget to open ${section} since ${module} is imported`, { section, import: module });
    }
}

/**
 * `open-duplicate`: the same name listed twice in plain top-level opens.
 */
export function openDuplicate(ctx) {
    const { openEntries } = ctx.scan;
    const seen = new Map();
    for (const e of openEntries) {
        if (e.scoped || e.selective || e.local) continue;
        if (seen.has(e.name)) {
            ctx.warn('open-duplicate', e.line, null, `\`${e.name}\` is already opened on line ${seen.get(e.name)}; drop the duplicate`);
            continue;
        }
        seen.set(e.name, e.line);
    }
}
/**
 * `open-merge`: consecutive plain (or consecutive `scoped`) top-level `open` commands
 * should be one `open A B C …` (resp. `open scoped A B C …`). Only blank lines may sit
 * between them; a comment, `import`, `set_option`, selective/`in` open, or a different
 * open kind breaks the run. Suggests the merged line.
 */
export function openMerge(ctx) {
    // runs of same mergeable kind with only blank lines between commands
    let run = [];
    const flush = () => {
        if (run.length < 2) {
            run = [];
            return;
        }
        const kind = run[0].kind;
        const names = run.flatMap((c) => c.names);
        const merged =
            kind === 'scoped'
                ? `open scoped ${names.join(' ')}`
                : `open ${names.join(' ')}`;
        const first = run[0];
        ctx.warn(
            'open-merge',
            first.start + 1,
            1,
            `merge ${run.length} consecutive \`open\` commands into one: \`${merged}\``,
            { suggested: merged },
        );
        run = [];
    };
    for (const c of ctx.scan.openCommands) {
        if (c.kind === 'other' || !c.names.length) {
            flush();
            continue;
        }
        if (!run.length) {
            run = [c];
            continue;
        }
        const prev = run[run.length - 1];
        if (c.blankGap && c.kind === prev.kind) {
            run.push(c);
        } else {
            flush();
            run = [c];
        }
    }
    flush();
}



/**
 * `open-prefix`: a reference `Random.Foo.Bar` while `open Random`, when `Foo.Bar` resolves to a real lemma under
 * `Lemma/Random/…` and no other **open** section also declares that short path — drop the leading `Random.`.
 * Uses the filesystem layout of `Lemma/<Section>/…/*.lean` (same as imports). Attribute-generated names that have
 * no `.lean` file of their own are skipped (no warning).
 */
const lemmaRestCache = new Map(); // root -> Map(section -> Set("A.B.C"))

function lemmaRests(root, section) {
    let byRoot = lemmaRestCache.get(root);
    if (!byRoot) {
        byRoot = new Map();
        lemmaRestCache.set(root, byRoot);
    }
    if (byRoot.has(section)) return byRoot.get(section);
    const rests = new Set();
    const base = path.join(root, 'Lemma', section);
    const walk = (dir, parts) => {
        let entries;
        try { entries = fs.readdirSync(dir, { withFileTypes: true }); } catch { return; }
        for (const e of entries) {
            if (e.name.startsWith('.')) continue;
            if (e.isDirectory()) walk(path.join(dir, e.name), parts.concat(e.name));
            else if (e.isFile() && e.name.endsWith('.lean') && !e.name.endsWith('.echo.lean')) {
                const stem = e.name.slice(0, -'.lean'.length);
                rests.add(parts.concat(stem).join('.'));
            }
        }
    };
    walk(base, []);
    byRoot.set(section, rests);
    return rests;
}

export function openPrefix(ctx) {
    if (!ctx.root) return;
    const { namespaces, openEntries } = ctx.scan;
    const { P } = ctx;
    // sections brought into scope by a plain (non-selective, non-scoped) `open` or by `namespace`
    const isOpened = (s) => {
        if (namespaces.has(s)) return true;
        return openEntries.some((e) => e.name === s && !e.scoped && !e.selective && !e.local);
    };
    const warnSecs = [...ctx.sections].filter(isOpened);
    if (!warnSecs.length) return;
    // ambiguity set = opened ∪ file's own Lemma/<Section>/ (even if not opened)
    const ambigSecs = new Set(warnSecs);
    if (ctx.file) {
        const m = ctx.file.replace(/\\/g, '/').match(/(?:^|\/)Lemma\/([^/]+)\//);
        if (m && ctx.sections.has(m[1])) ambigSecs.add(m[1]);
    }
    const restsOf = new Map([...ambigSecs].map((s) => [s, lemmaRests(ctx.root, s)]));
    const reported = new Set(); // `${line}:${section}.${short}` once
    for (const section of warnSecs) {
        const rests = restsOf.get(section);
        if (!rests?.size) continue;
        // `Random.Foo.Bar.Baz` — at least one segment after the section (a lemma path, not a bare name)
        const esc = section.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
        const re = new RegExp(
            `(?<![\\w.])${esc}\\.((?:[\\p{L}_][\\p{L}\\p{N}_'₀-₉]*\\.)+[\\p{L}_][\\p{L}\\p{N}_'₀-₉]*)`,
            'gu',
        );
        for (let i = 0; i < P.code.length; i++) {
            const line = P.code[i];
            let m;
            re.lastIndex = 0;
            while ((m = re.exec(line))) {
                const short = m[1];
                // must be a real lemma under this section
                if (!rests.has(short)) continue;
                // unambiguous among open (+ own) sections
                let owners = 0;
                for (const other of ambigSecs) {
                    if (restsOf.get(other)?.has(short)) owners++;
                }
                if (owners !== 1) continue;
                const key = `${i + 1}:${section}.${short}`;
                if (reported.has(key)) continue;
                reported.add(key);
                const full = `${section}.${short}`;
                ctx.warn(
                    'open-prefix',
                    i + 1,
                    m.index + 1,
                    `drop leading \`${section}.\`: \`${full}\` is unambiguous under \`open ${section}\` — write \`${short}\``,
                    { section, short, full, stmt: full },
                );
            }
        }
    }
}


/**
 * `attr-docstring`: `@[path, <other attrs>]` on `lemma main` without the `/-- attribute generated: … -/` list
 * (exactly the precondition of `scripts/docstring.js`).  The legacy `| attributes | lemma |` table is not accepted.
 */
const CUSTOM_ATTR_HEADS = new Set([
    'main', 'comm', 'mp', 'mpr', 'mp.comm', 'mpr.comm', 'comm.is', 'is.comm',
    'mt', 'mp.mt', 'mpr.mt', 'Or.inl', 'Or.inr', 'mpr.left', 'mpr.right', 'mp.left', 'mp.right',
    'And.left', 'And.right', 'fin', 'fin.comm', 'fin.mp', 'fin.mpr', 'val', 'Fun', 'Fun.comm', 'Fun.mp', 'Fun.mpr', 'subst', 'cast', 'cast.fin', 'cast.Fun',
    'mp and', 'mpr and', 'mp.comm and', 'mpr.comm and',
]);

/** Strip Lean «» escapes so keyword attrs like «fun» match CUSTOM_ATTR_HEADS. */
function attrHeadToken(t) {
    if (/^(mp|mpr|mp\.comm|mpr\.comm) and$/.test(t)) return t;
    const head = t.split(/\s+/)[0];
    if (head.startsWith('«') && head.endsWith('»') && head.length >= 2) return head.slice(1, -1);
    return head;
}

export function attrDocstring(ctx) {
    const src = ctx.source.replace(/\r\n?/g, '\n');
    const re = /@\[path,\s*([^\]]+)\]\s*\nprivate lemma main\b/g;
    let m;
    while ((m = re.exec(src))) {
        const custom = m[1].split(',').map((t) => t.trim()).filter(Boolean)
            .map(attrHeadToken)
            .filter((t) => t !== 'main' && CUSTOM_ATTR_HEADS.has(t));
        if (!custom.length) continue;
        const before = src.slice(0, m.index);
        const generated = /\/--\s*\nattribute generated:[\s\S]*?\n-\/\s*\n+$/.exec(before);
        if (generated) {
            const prefix = before.slice(0, generated.index);
            const blankRun = /\n((?:[ \t]*\n)+)$/.exec(prefix);
            if (blankRun) {
                const wrapper = prefix.slice(0, prefix.length - blankRun[0].length).split('\n').at(-1)?.trimEnd() ?? '';
                if (/^(?:set_option|open|variable|include|omit|universe)\b.*\bin$/.test(wrapper)) {
                    const blanks = blankRun[1].split('\n').length - 1;
                    const firstBlankLine = prefix.split('\n').length - blanks;
                    ctx.warn(
                        'attr-docstring-spacing',
                        firstBlankLine,
                        1,
                        'no blank lines between a local `set_option … in` / `open … in` wrapper and the docstring it applies to',
                        { fix: { blankLines: 0, at: firstBlankLine } },
                    );
                }
            }
            // `-- prose` immediately before the generated block is outside the
            // `/-- … -/` docstring, so Lean does not attach it to `main`. It
            // usually remains from before `docstring.js` inserted the list.
            const prose = prefix;
            const comment = /(?:^|\n)([ \t]*--(?!\s*(?:given|imply|proof)\b|created on\b|updated on\b)[^\n]*)\n\s*$/.exec(prose);
            if (comment) {
                const start = comment.index + comment[0].lastIndexOf(comment[1]);
                const line = prose.slice(0, start).split('\n').length;
                const col = comment[1].length - comment[1].trimStart().length + 1;
                ctx.warn('attr-docstring-prose', line, col,
                    'this `--` comment is outside the `/-- … -/` attribute docstring and will not be attached to the lemma; ' +
                    'move its text into the docstring prose above `attribute generated:` (or delete it if redundant)');
            }
            continue;
        }
        const line = before.split('\n').length;
        ctx.warn('attr-docstring', line, 1,
            `\`@[path, ${m[1].trim()}]\` has no attribute docstring list; run \`node scripts/docstring.js ${ctx.file ?? '<file>'}\``);
    }
}

const ymd = (d) => `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;

const CREATED_DATE_RE = /^\s*--\s*created on\s+(\d{4}-\d{2}-\d{2})\s*$/;
const UPDATED_DATE_RE = /^\s*--\s*updated on\s+(\d{4}-\d{2}-\d{2})\s*$/;

/** Created/updated directives from the shared parse tree. Trailing date
 *  comments can be nested in proof statements before relocation, so walk all
 *  nodes; their `line` is 1-based. */
function dateDirectivesFromAst(tree) {
    let created = null;
    let updated = null;
    let hasDeclarations = false;
    const stack = [tree];
    while (stack.length) {
        const node = stack.pop();
        if (!node || typeof node !== 'object') continue;
        if (/^Lean(?:Lemma|Theorem|Def|Instance|Structure|Class|Abbrev|Axiom|Inductive)$/.test(node.constructor?.name ?? ''))
            hasDeclarations = true;
        if (node.constructor?.name === 'LeanLineComment') {
            const text = `-- ${node.text}`;
            const c = CREATED_DATE_RE.exec(text);
            if (c) {
                const siblings = node.parent?.args ?? [];
                const index = siblings.indexOf(node);
                let previousLine = null;
                for (let i = index - 1; i >= 0; i--) {
                    const previous = siblings[i];
                    if (!previous || previous.constructor?.name === 'LeanCaret') continue;
                    previousLine = previous.constructor?.name === 'LeanLineComment'
                        ? previous.line
                        : Lean.lastSourceLine(previous);
                    break;
                }
                created ??= {
                    date: c[1],
                    line: node.line,
                    blanksBefore: previousLine == null ? null : Math.max(0, node.line - previousLine - 1),
                };
            }
            const u = UPDATED_DATE_RE.exec(text);
            if (u) updated = { date: u[1], line: node.line };
        }
        const children = node.args ?? [];
        for (let i = children.length - 1; i >= 0; i--) stack.push(children[i]);
    }
    return { created, updated, hasDeclarations };
}

/**
 * Dates (`-- created on YYYY-MM-DD`, `-- updated on YYYY-MM-DD`, at the end of every lemma file):
 *   `date-created-missing`, `date-updated-same` (updated == created ⇒ omit it), `date-order` (updated before created,
 *   or a date in the future), `date-spacing` (exactly two blank lines before `-- created on`),
 *   `date-updated-stale` (real non-footer diff vs HEAD and neither date is today),
 *   `date-updated-backward` (updated date earlier than the one in HEAD),
 *   `date-created-changed` (existing creation date changed or removed).
 */
export function dates(ctx) {
    const today = ctx.today ?? ymd(new Date());
    // Date directives are read only from the shared parse tree; when parsing
    // is unavailable this AST-dependent rule stays silent.
    if (!ctx.tree) return;
    const directives = dateDirectivesFromAst(ctx.tree);
    const created = directives.created;
    const updated = directives.updated;
    const checkCreation = ctx.isLemmaFile && ctx.ruleEnabled('date-created-changed');
    const checkBackward = ctx.isLemmaFile && updated && ctx.ruleEnabled('date-updated-backward');
    const checkStale = ctx.isLemmaFile && created && created.date !== today && updated?.date !== today &&
        ctx.ruleEnabled('date-updated-stale');
    const diff = checkCreation || checkBackward || (checkStale && ctx.contentChanged === undefined)
        ? ctx.readDateDiff?.()
        : null;
    // Use the patch as a filter. Parse the baseline before treating a matching
    // line in the patch as a Lean date directive.
    let creationChanged = false;
    if ((checkCreation && diff?.createdDateRemoved) || (checkBackward && diff?.updatedDateTouched)) {
        const headSource = ctx.readHeadSource?.();
        const headTree = headSource == null ? null : parseAst(headSource);
        const previous = headTree ? dateDirectivesFromAst(headTree) : null;
        if (checkCreation && diff?.createdDateRemoved && previous?.created && previous.created.date !== created?.date) {
            creationChanged = true;
            ctx.warn('date-created-changed', created?.line ?? ctx.tree.args?.at(-1)?.line ?? null, 1,
                `the creation date must stay ${previous.created.date}; restore \`-- created on ${previous.created.date}\` from HEAD`);
        }
        if (checkBackward && diff?.updatedDateTouched && previous?.updated && updated.date < previous.updated.date) {
            ctx.warn('date-updated-backward', updated.line, 1,
                `updated date ${updated.date} is earlier than ${previous.updated.date} in HEAD`);
        }
    }
    if (!created) {
        if (ctx.isLemmaFile && directives.hasDeclarations && !creationChanged)
            ctx.warn('date-created-missing', ctx.tree.args?.at(-1)?.line ?? null, null, `no \`-- created on ${today}\` line at the end of the file`);
        return;
    }
    // Exactly two blank lines before `-- created on`; the gap comes from AST
    // node lines, not from scanning raw source lines.
    if (created.blanksBefore != null && created.blanksBefore !== 2) {
        ctx.warn(
            'date-spacing',
            created.line,
            1,
            `exactly two blank lines before \`-- created on\` (got ${created.blanksBefore})`,
        );
    }
    if (updated && updated.date === created.date) {
        ctx.warn('date-updated-same', updated.line, 1, `\`updated on ${updated.date}\` equals the created date; delete this line`);
    } else if (updated && updated.date < created.date) {
        ctx.warn('date-order', updated.line, 1, `updated date ${updated.date} is before the created date ${created.date}`);
    }
    for (const d of [created, updated]) {
        if (d && d.date > today) ctx.warn('date-order', d.line, 1, `date ${d.date} is in the future (today is ${today})`);
    }
    const contentChanged = ctx.contentChanged === undefined ? diff?.contentChanged : ctx.contentChanged;
    if (checkStale && contentChanged) {
        ctx.warn(
            'date-updated-stale',
            updated?.line ?? created.line,
            1,
            `file changed since HEAD; set \`-- updated on ${today}\``,
        );
    }
}

/**
 * `decl-keyword-dir` (text fallback; the AST rule in `astRules.js` reads the keyword from the node class):
 * `theorem` in a `Lemma/` file. `ctx.decls` comes from the comment/string-blanked source and only matches the keyword
 * at the start of a declaration line (after `@[…]` / modifiers).
 */
export function declKeywordDirText(ctx) {
    if (ctx.astCovered.has('decl-keyword-dir')) return;
    if (!/(^|\/)Lemma\//.test(String(ctx.file ?? '').replace(/\\/g, '/'))) return;
    for (const d of ctx.decls) {
        if (d.kind !== 'theorem') continue;
        ctx.warn('decl-keyword-dir', d.line + 1, 1, `\`theorem${d.name ? ` ${d.name}` : ''}\` in \`Lemma/\`: declare it with \`lemma\``);
    }
}

/**
 * `decl-keyword-lemma` (text scan): `instance` / `class` / `structure` / `macro` / `syntax` are not
 * allowed in `Lemma/` files — move the declaration out of `Lemma/`. Scans the comment/string-blanked
 * source (`P.code`) at column 0, mirroring `DECL_RE`'s `@[…]` / modifier prefix. Text-only on purpose:
 * lean.js parses `structure … where` as raw tokens (no declaration node), so an AST rule could never
 * see it, and `macro` / `syntax` are not in `DECL_RE`. It runs on every file (not gated by
 * `astCovered`) so it covers `structure` even when the AST parse succeeds.
 */
const LEMMA_BANNED_DECL_RE = /^((?:@\[[^\]]*\]\s*)?)((?:(?:private|public|protected|noncomputable|unsafe|partial|nonrec)\s+)*)(instance|class|structure|macro|syntax)\b\s*([^\s:({[⦃]*)/;

export function declKeywordLemmaText(ctx) {
    if (!/(^|\/)Lemma\//.test(String(ctx.file ?? '').replace(/\\/g, '/'))) return;
    if (/\.echo\.lean$/.test(String(ctx.file ?? ''))) return; // generated by render.js --echo, not handwritten source
    const { code } = ctx.P;
    for (let i = 0; i < code.length; i++) {
        const m = LEMMA_BANNED_DECL_RE.exec(code[i]);
        if (!m) continue;
        const kind = m[3];
        const name = m[4];
        const col = m[1].length + m[2].length + 1; // 1-based column of the keyword
        ctx.warn('decl-keyword-lemma', i + 1, col,
            `\`${kind}${name ? ` ${name}` : ''}\` is not allowed in \`Lemma/\` files: move this declaration out of \`Lemma/\``);
    }
}

/**
 * `blank-sublemmas`: consecutive `private lemma` declarations must be separated by
 * exactly one blank line (not two or more). Doc comments `/-- … -/` and `@[…]` on the
 * next sublemma count as its lead; blanks inside a proof are out of scope.
 */
export function blankSublemmas(ctx) {
    const { P, decls } = ctx;
    const { raw } = P;

    const isPrivateLemma = (d) =>
        d.kind === 'lemma' && /\bprivate\b/.test(P.code[d.line] ?? '');

    /** 0-based first line of decl lead: optional `/-- … -/` (or `/- … -/`), then `@[…]`, then keyword. */
    const leadStart = (d) => {
        let i = d.attrLine >= 0 ? d.attrLine : d.line;
        let j = i - 1;
        while (j >= 0 && /^\s*$/.test(raw[j])) j--;
        if (j < 0 || !raw[j].includes('-/')) return i;
        // Walk characters backward from this line to the matching `/-` opener.
        const text = raw.slice(0, j + 1).join('\n');
        let pos = text.length - 1;
        while (pos > 0 && !(text[pos - 1] === '-' && text[pos] === '/')) pos--;
        if (pos <= 0) return i;
        let depth = 1;
        pos -= 2;
        while (pos >= 0 && depth > 0) {
            if (pos > 0 && text[pos - 1] === '-' && text[pos] === '/') {
                depth++;
                pos -= 2;
                continue;
            }
            if (pos > 0 && text[pos - 1] === '/' && text[pos] === '-') {
                depth--;
                pos -= 2;
                continue;
            }
            pos--;
        }
        // `pos + 1` is the start of the opening `/-`; convert to line index.
        const startLine = text.slice(0, Math.max(0, pos + 1)).split('\n').length - 1;
        return Math.min(startLine, i);
    };

    for (let k = 0; k + 1 < decls.length; k++) {
        const a = decls[k];
        const b = decls[k + 1];
        if (!isPrivateLemma(a) || !isPrivateLemma(b)) continue;
        const head = leadStart(b);
        if (head <= a.end) continue;
        let blanks = 0;
        let secondBlank = null;
        let pure = true;
        for (let i = a.end; i < head; i++) {
            if (/^\s*$/.test(raw[i])) {
                blanks++;
                if (blanks === 2) secondBlank = i;
            } else {
                pure = false;
                break;
            }
        }
        if (!pure || blanks < 2) continue;
        const n = blanks;
        ctx.warn(
            'blank-sublemmas',
            (secondBlank ?? a.end) + 1,
            1,
            n === 2
                ? 'two blank lines between sublemmas; use one'
                : `${n} blank lines between sublemmas; use one`,
        );
    }
}


/** Keep simple selections. Qualify only names containing a namespace separator. */
export function openDottedSelection(ctx) {
    for (const { name, selection, scoped, line } of ctx.scan.openEntries) {
        if (scoped || !selection?.includes('.')) continue;
        const dotted = [];
        for (const [id] of selection.matchAll(/(?:«[^»]*»|[^\s()«»])+/gu)) {
            if (id.replace(/«[^»]*»/gu, '').includes('.')) dotted.push(id);
        }
        if (!dotted.length) continue;
        ctx.warn('open-dotted-selection', line, 1,
            `remove dotted names from the selective open of \`${name}\` and use ${dotted.map(id => `\`${name}.${id}\``).join(', ')} at call sites`);
    }
}

/**
 * `open-hiding`: under Lemma/, ban top-level `open … hiding …` / `open … renaming …`.
 * Selective `open NS (a b)` stays allowed. Not an AGENTS.md rule (user request via Hyperreal / Body).
 */
export function openHiding(ctx) {
    if (!ctx.isLemmaFile) return;
    for (const { start, modifier, code } of ctx.scan.openCommands) {
        if (!modifier) continue;
        const shown = code.trim();
        ctx.warn(
            'open-hiding',
            start + 1,
            1,
            '`' + shown + '`: `open … ' + modifier + '` is not allowed in Lemma',
        );
    }
}

/**
 * `path-private`: in a file that does not begin with `module` (a plain `import …` file), every
 * `lemma` / `theorem` tagged `@[path]` must be `private`. A file that begins with `module` publishes
 * through `public` / `private` visibility instead, so it is skipped.
 *
 * The attribute and the declaration keyword are usually on separate lines (`@[path]` then
 * `private lemma main`), the attribute may share its bracket list with others (`@[path, comm]`) or
 * span several lines, and the declaration may be preceded by `private` or `public`. So this reads
 * the whole `@[… ]` block(s) and then the declaration instead of matching a single line.
 */
export function pathPrivate(ctx) {
    if (ctx.file && /\.echo\.lean$/.test(ctx.file)) return;
    const { raw, code } = ctx.P;
    if (/^module\b/.test(raw[0] ?? '')) return;
    for (let i = 0; i < code.length; i++) {
        if (!/^@\[/.test(code[i])) continue;
        // collect the run of `@[… ]` blocks (skipping blank / blanked-comment lines) that precede the declaration
        const attrs = [];
        let line = i;
        let col = 0;
        let ok = true;
        for (;;) {
            while (col < code[line].length && /\s/.test(code[line][col])) col++;
            if (col >= code[line].length) {
                let next = line + 1;
                while (next < code.length && /^\s*$/.test(code[next])) next++;
                if (next >= code.length) { ok = false; break; }
                line = next;
                col = 0;
                continue;
            }
            if (!code[line].startsWith('@[', col)) break;
            const block = attrBlock(code, line, col);
            if (!block) { ok = false; break; }
            attrs.push(block.text);
            line = block.endLine;
            col = block.endCol + 1;
        }
        if (!ok) continue;
        const decl = /^((?:(?:private|public|protected|noncomputable|unsafe|partial|nonrec)\s+)*)(lemma|theorem)\b\s*([^\s:({[⦃]*)/.exec(code[line].slice(col));
        if (!decl) continue;
        if (!attrs.some((t) => splitTop(t, ',').some((a) => a.trim() === 'path'))) continue;
        if (/\bprivate\b/.test(decl[1])) continue;
        const name = decl[3];
        ctx.warn(
            'path-private',
            line + 1,
            col + 1,
            `\`@[path]\` ${decl[2]}${name ? ` \`${name}\`` : ''} in a file that does not begin with \`module\` must be \`private\``,
        );
    }
}

/** The `@[… ]` list starting at (line, col) of `code`; `text` is the inner content (no `@[` / `]`). */
function attrBlock(code, line, col) {
    let depth = 0;
    let text = '';
    for (let j = line; j < code.length; j++) {
        const l = code[j];
        for (let k = j === line ? col : 0; k < l.length; k++) {
            const ch = l[k];
            if (ch === '[') {
                depth++;
                text += ch;
            } else if (ch === ']') {
                depth--;
                if (depth === 0) return { text: text.slice(2), endLine: j, endCol: k };
                text += ch;
            } else {
                text += ch;
            }
        }
        text += '\n';
    }
    return null;
}

/**
 * `lemma-namespace`: on Lemma/ files, ban top-level `namespace` / `section` / `variable(s)` / `universe`.
 * Comments/strings are blanked by prepare, so `-- namespace …` is clean. Non-Lemma files skip.
 */
export function lemmaNamespace(ctx) {
    if (!ctx.isLemmaFile) return;
    const { P } = ctx;
    const checkAlias = ctx.ruleEnabled('lemma-public-alias') && !/\.echo\.lean$/.test(ctx.file ?? '');
    for (let i = 0; i < P.code.length; i++) {
        const line = P.code[i];
        if (checkAlias && /^\s*(?:(?:public|private|protected)\s+)?alias(?=\s|$)/u.test(line)) {
            const name = /:=\s*([^\s]+)\s*$/.exec(line)?.[1];
            const module = ctx.file?.replace(/\\/g, '/').match(/(?:^|\/)Lemma\/(.+)\.lean$/)?.[1].replaceAll('/', '.');
            const exported = module && name && ctx.decls.some(d =>
                d.line < i && d.name === name && hasPathAttribute(ctx, d));
            const canonical = exported ? ` \`${module}${name === 'main' ? '' : '.' + name}\`` : '';
            ctx.warn('lemma-public-alias', i + 1, line.search(/\S/) + 1,
                `use the canonical \`@[path]\` export${canonical} in callers and remove \`${line.trim()}\``);
            continue;
        }
        let kind = null;
        if (/^namespace\s+\S/.test(line)) kind = 'namespace';
        else if (/^section\s+\S/.test(line)) kind = 'section';
        else kind = binderCommand(line);
        if (!kind) continue;
        const shown = (P.raw[i] ?? '').trim();
        ctx.warn(
            'lemma-namespace',
            i + 1,
            1,
            `\`${shown}\`: ${kind} within Lemma is not allowed`,
        );
    }
}

/** Whether the declaration's contiguous attribute prefix contains `@[path]`. */
function hasPathAttribute(ctx, decl) {
    for (let line = decl.attrLine; line >= 0 && line <= decl.line;) {
        const match = /^\s*@\[/.exec(ctx.P.code[line] ?? '');
        if (!match) break;
        const block = attrBlock(ctx.P.code, line, match[0].length - 2);
        if (!block) break;
        if (splitTop(block.text, ',').some((attr) => attr.trim() === 'path')) return true;
        line = block.endLine + 1;
        while (line < decl.line && !ctx.P.code[line].trim()) line++;
    }
    return false;
}

/**
 * `lemma-main-name`: every Lemma file with top-level `lemma`/`theorem` declarations must have
 * at least one `main` declaration carrying `@[path]`. Helper/support lemmas keep descriptive
 * names and need not carry `@[path]`. Module files follow the same rule as legacy import files.
 */
export function lemmaMainName(ctx) {
    if (!ctx.isLemmaFile) return;
    if (ctx.file && /\.echo\.lean$/.test(ctx.file)) return;
    const topLemmas = ctx.decls.filter((d) => d.kind === 'lemma' || d.kind === 'theorem');
    if (topLemmas.length === 0) return;
    const main = topLemmas.find((d) => d.name === 'main' && hasPathAttribute(ctx, d));
    if (main) return;
    const first = topLemmas[0];
    const bareMain = topLemmas.find((d) => d.name === 'main');
    const anchor = bareMain ?? first;
    const detail = bareMain
        ? '`main` exists but is missing `@[path]`'
        : `currently the first declaration is \`${first.name}\``;
    ctx.warn(
        'lemma-main-name',
        anchor.line + 1,
        1,
        `Lemma files must have a \`lemma main\` attributed with \`@[path]\` (${detail})`,
    );
}
