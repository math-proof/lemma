import { blankLeanComments } from '../lint/scan.js';

/** Skip Markdown fences before looking for math in each stretch of prose. */
function* proseRanges(text) {
    let start = 0;
    let fence;
    for (const line of text.matchAll(/[^\n]*(?:\n|$)/g)) {
        const marker = /^ {0,3}(`{3,}|~{3,})([^\n]*)/.exec(line[0]);
        if (!marker) continue;
        const [, run, tail] = marker;
        if (fence) {
            if (run[0] === fence[0] && run.length >= fence.length && !tail.trim()) {
                fence = undefined;
                start = line.index + line[0].length;
            }
        } else if (run[0] === '~' || !tail.includes('`')) {
            yield [start, line.index];
            fence = run;
        }
    }
    if (!fence) yield [start, text.length];
}

function* dollarMath(text) {
    for (const [start, end] of proseRanges(text)) {
        const prose = text.slice(start, end);
        const tokens = [...prose.matchAll(/\\+|\x60+|\$+|\n/g)];
        const closingTicks = new Map();
        const nextTick = new Map();
        for (let i = tokens.length - 1; i >= 0; i--) {
            const run = tokens[i][0];
            if (run[0] !== '`') continue;
            if (closingTicks.has(run.length)) nextTick.set(i, closingTicks.get(run.length));
            closingTicks.set(run.length, i);
        }
        let inline;
        let display;
        for (let i = 0; i < tokens.length; i++) {
            const { 0: run, index } = tokens[i];
            if (run === '\n') {
                inline = undefined;
                continue;
            }
            const previous = tokens[i - 1];
            const escaped = previous?.[0][0] === '\\' &&
                previous.index + previous[0].length === index && previous[0].length % 2 === 1;
            if (escaped) continue;
            if (run[0] === '`' && nextTick.has(i)) {
                inline = display = undefined;
                i = nextTick.get(i);
                continue;
            }
            if (run === '$$') {
                inline = undefined;
                if (display !== undefined && /\S/.test(prose.slice(display + 2, index))) {
                    yield { offset: start + display, display: true };
                    display = undefined;
                } else {
                    display = index;
                }
            } else if (run === '$' && display === undefined) {
                const next = prose[index + 1];
                // A dollar immediately before a digit can open math or a price,
                // but cannot close math. This keeps adjacent prices separate.
                if (inline !== undefined && index > inline + 1 &&
                    /\S/.test(prose[index - 1]) && !/[0-9]/.test(next ?? '')) {
                    yield { offset: start + inline, display: false };
                    inline = undefined;
                } else {
                    inline = next && /\S/.test(next) ? index : undefined;
                }
            }
        }
    }
}

export function* docstringMathWarnings(source) {
    const docstrings = [];
    blankLeanComments(source, docstrings);
    let cursor = 0;
    let line = 1;
    let lineStart = 0;
    for (const { start, end } of docstrings) {
        for (const { offset, display } of dollarMath(source.slice(start, end))) {
            const index = start + offset;
            while (cursor < index) {
                if (source[cursor++] === '\n') {
                    line++;
                    lineStart = cursor;
                }
            }
            const delimiters = display ? '\\[...\\]' : '\\(...\\)';
            yield {
                line,
                col: index - lineStart + 1,
                message: 'use ' + delimiters + ' for ' + (display ? 'display' : 'inline') + ' math in docstrings',
            };
        }
    }
}
