/**
 * Shape rules:
 * - `"_"` and leaf names `$1`, `$2`, … / bound `?0`, `?1`, … are holes; `""` is
 *   an empty slot and contributes nothing at all; a numeric string is a literal.
 * - A big operator's first argument (the binder/scope slot holding
 *   `{In: [binder, set]}`, `{Colon: [binder, type]}`, or the stacked `{And: […]}`
 *   form) is replaced by a single `_`; only the body is rendered.
 * - `{Head: [args…]}` → `Head` followed by each argument, parenthesised when
 *   it is not a hole: `{"Get":["_","0"]}` → `Get_(0)`, `{"Card":["_"]}` → `Card_`.
 * - `{"Get":[obj, {Slice: [lo, hi]}]}` keeps both constructors; the empty lower
 *   bound of `s[:k]` is dropped, so it becomes `Get_(Slice_)`.
 * - `{Semicolon: […]}` preserves `LeanSemicolon` notation identity:
 *   `K[T;T⁻¹]` becomes `Get_(Semicolon_(Inv_))`, suggesting `Get_Semicolon_Inv`.
 * - A bare array is a headless JSON node: a compound-head application spine
 *   `[headJson, …rest]` (see `LeanArgsSpaceSeparated.toJSON`) or a list such as
 *   a comma-separated body (`LeanArgs.toJSON`), so it renders as one hole `_`;
 *   a named application is `{Head: [args…]}` and keeps `Head`.
 *
 * Big operators ignore the binder/domain entirely (see `stripBinderDomains`), so
 * De Bruijn indices and the membership/type annotation never reach a suggestion.
 */
import { jsonHead } from './base.js';

/**
 * `toJSON` names free leaves `$1`, `$2`, … and bound ones `?0`, `?1`, … (De Bruijn depth);
 * the regex renders every one of them as a `_` hole, since suggestions ignore identity.
 */
const isHole = (node) =>
    node == null ||
    node === "_" ||
    (typeof node === "string" && /^[$?]\d+$/u.test(node));

const regexFormat = {
    literal: (value) => value,
    group: (value) => "(" + value + ")",
    join: (parts) => parts.join(""),
};

/** @returns {string|null} regex fragment; null = hole `_`, "" = empty slot. */
function convert(node, format = regexFormat) {
    if (node === "") return "";
    if (isHole(node)) return null;
    if (typeof node === "string") return format.literal(node);
    // A bare array is a headless node (compound-head spine or comma list): it
    // has no head name, so it is one hole.
    if (Array.isArray(node)) return null;
    const entries = Object.entries(node);
    if (entries.length !== 1) return null;
    const [head, args0] = entries[0];
    const args = Array.isArray(args0) ? args0 : [args0];
    // `𝟙` is the nullary head `One`. A path token spells it `1` (`Get1`, not `GetOne`).
    const spelled = head === "One" && args.length === 0 ? "1" : head;

    const parts = [format.literal(spelled)];
    for (const arg of args) {
        const frag = convert(arg, format);
        if (frag === "") continue;
        parts.push(frag == null ? format.literal("_") : format.group(frag));
    }
    return format.join(parts);
}

/**
 * @param {object|string} node result of `LeanNode.toJSON()`
 * @returns {string} stored hole regex (`_` when the whole node is a hole)
 */
export function json2regex(node) {
    return convert(stripBinderDomains(node)) ?? "_";
}

function matchImplyHoleRegex(regex, suggestion) {
    const pattern = new RegExp("^" + regex.replaceAll("(", "(_|") + "$");
    // Each explicit hole or omitted group can contribute one padding character.
    const maxPadding = regex.match(/[_\(]/g)?.length ?? 0;
    for (let padding = 0; padding <= maxPadding; padding++) {
        if (pattern.test(suggestion + "_".repeat(padding))) return true;
    }
    return false;
}

/** Check a path suggestion against a stored hole-regex. */
export function suggestionMatches(regex, suggestion) {
    return typeof regex === "string" && typeof suggestion === "string" &&
        suggestion.length > 0 && !/_{3,}|_$/.test(suggestion) &&
        matchImplyHoleRegex(regex, suggestion);
}

function dagBuilder() {
    const nodes = [];
    const ids = new Map();

    function intern(node) {
        const key = JSON.stringify(node);
        if (!ids.has(key)) {
            ids.set(key, nodes.length);
            nodes.push(node);
        }
        return ids.get(key);
    }

    return { nodes, intern };
}

/** Build the hole-regex DAG directly from a Lean node's JSON tree. */
export function json2dag(node) {
    const format = {
        literal: (token) => [token],
        group: (parts) => [{ group: parts }],
        join: (parts) => parts.flat(),
    };
    const { nodes, intern } = dagBuilder();

    function walk(parts) {
        const children = [];
        let text = "";
        function flush() {
            for (const token of text.match(/_|[^_]+/g) ?? []) children.push(intern({ token }));
            text = "";
        }
        for (const part of parts) {
            if (typeof part === "string") {
                text += part;
            } else {
                flush();
                children.push(intern({ group: walk(part.group) }));
            }
        }
        flush();
        return children;
    }

    const parts = convert(stripBinderDomains(node), format) ?? ["_"];
    intern({ sequence: walk(parts) });
    return nodes;
}

/** Intern identical regex subtrees in postorder, with the root last. */
export function regex2dag(regex) {
    const tokens = regex.match(/[()_]|[^()_]+/g) ?? [];
    const { nodes, intern } = dagBuilder();
    let index = 0;

    function walk(kind) {
        const children = [];
        while (index < tokens.length && tokens[index] !== ")") {
            const token = tokens[index++];
            children.push(token === "(" ? walk("group") : intern({ token }));
        }
        if (kind === "group" && tokens[index++] !== ")") {
            throw new Error("Unclosed regex group");
        }
        return intern({ [kind]: children });
    }

    walk("sequence");
    if (index !== tokens.length) throw new Error("Unexpected closing regex parenthesis");
    return nodes;
}

/**
 * Compute a longest valid suggestion that expands each named subtree at most once.
 * At most one `_` hole may precede text; a longer run is only allowed as trailing
 * padding. Path suggestions therefore never contain `__`.
 */
export function dag2suggession(dag) {
    // State 2 represents any run of at least two pending underscores. Such a run
    // can be discarded as trailing padding, but cannot precede text.
    const pendingCounts = [0, 1, 2];
    const results = [];

    function keepLongest(paths, candidate) {
        const { pending, used, text } = candidate;
        const key = (used << 2n) | BigInt(pending);
        if (text.length > (paths.get(key)?.text.length ?? -1)) paths.set(key, candidate);
    }

    for (const [id, node] of dag.entries()) {
        const transitions = pendingCounts.map((incoming) => {
            const omitted = { pending: Math.min(incoming + 1, 2), used: 0n, text: "" };
            if (node.token === "_") return [omitted];
            if (node.token !== undefined) {
                return incoming < 2
                    ? [{ pending: 0, used: 0n, text: "_".repeat(incoming) + node.token }]
                    : [];
            }

            const children = node.group ?? node.sequence;
            const head = dag[children[0]]?.token;
            const used = head && head !== "_" ? 1n << BigInt(id) : 0n;
            let paths = [{ pending: incoming, used, text: "" }];
            for (const child of children) {
                const next = new Map();
                for (const prefix of paths) {
                    for (const suffix of results[child][prefix.pending]) {
                        if ((prefix.used & suffix.used) !== 0n) continue;
                        keepLongest(next, {
                            pending: suffix.pending,
                            used: prefix.used | suffix.used,
                            text: prefix.text + suffix.text,
                        });
                    }
                }
                paths = [...next.values()];
            }
            if (node.group) paths.push(omitted);
            return paths;
        });
        results.push(transitions);
    }

    let suggestion = "";
    for (const { text } of results.at(-1)?.[0] ?? []) {
        if (text.length > suggestion.length) suggestion = text;
    }
    return suggestion;
}

/** Canonical text, used only to decide whether two arguments are identical. */
function canon(node) {
    if (Array.isArray(node)) return `[${node.map(canon).join(",")}]`;
    if (node && typeof node === "object") {
        return `{${Object.keys(node).sort().map((k) => k + ":" + canon(node[k])).join(",")}}`;
    }
    return JSON.stringify(node);
}

/** Regex ignores leaf identity, so pluralisation compares shape with every leaf as `_`. */
function anonymize(node) {
    if (Array.isArray(node)) return node.map(anonymize);
    if (node && typeof node === "object") {
        const head = headOf(node);
        return head ? { [head]: anonymize(node[head]) } : node;
    }
    return isHole(node) ? "_" : node;
}

/** JSON heads of big operators: their first argument is the binder domain. */
const bigOpHeads = new Set([
    "All", "Any", "Argmax", "Argmin", "Bigcap", "Bigcup", "Deriv", "Expect", "Grad",
    "Inf", "Integral", "Lim", "Max", "Min", "Prob", "Prod", "Stack", "Sum", "Sup", "Var",
]);

/**
 * JSON heads of a binder domain — the first argument of a big operator:
 * membership `x ∈ s` (`In`), typing `x : α` (`Colon`), a range condition
 * `i < n` / `i ≤ n` / `i > n` / `i ≥ n` (`Lt`/`Le`/`Gt`/`Ge`), or a conjunction
 * of such binders (`And`). A plain type application such as `List α` has a type
 * head (`List`) instead, so it is not a binder. (`≠`/`!=` is boolean inequality
 * and yields a leaf, not a binder head.)
 */
const binderDomainHeads = new Set(["In", "Colon", "And", "Lt", "Le", "Gt", "Ge"]);

export function isBinderDomain(node) {
    return binderDomainHeads.has(headOf(node));
}

/**
 * Regex ignores the bound variable entirely: a big operator's first argument (the binder/scope
 * slot) becomes a single `_` hole, and only its body is considered.
 */
function stripBinderDomains(node) {
    if (Array.isArray(node)) return node.map(stripBinderDomains);
    if (!node || typeof node !== "object") return node;
    const head = headOf(node);
    if (!head) return node;
    const args = argsOf(node);
    // A big operator's first argument is its binder domain, which the regex
    // ignores. `×` (Lean_times) shares the `Prod` head but its first argument is
    // a type application (`List …`), not a binder domain, so for `Prod` the
    // elision only applies when that argument really is a binder (`In`/`Colon`/
    // …); this keeps both sides of `A × B` (`ProdList_Expr`).
    // A binder and a body are two arguments. One argument is a projection
    // (`v.sum` → `{Sum: [v]}`); that summand is the term, not a binder hole.
    if (bigOpHeads.has(head) && args.length >= 2 && (head !== "Prod" || isBinderDomain(args[0]))) {
        return { [head]: ["_", ...args.slice(1).map(stripBinderDomains)] };
    }
    // A 3-part slice `x[a:b:c]` keeps its `(a:b)` bound as a whole `Colon`
    // node (see `colon.js`), but the regex ignores it like a big operator's
    // binder domain: only the step remains. `x[a:b]` has no `Colon` bound and
    // is unchanged.
    if (head === "Slice" && args.length && headOf(args[0]) === "Colon")
        return { Slice: ["_", ...args.slice(1).map(stripBinderDomains)] };
    return { [head]: args.map(stripBinderDomains) };
}

const headOf = (node) =>
    node && typeof node === "object" && !Array.isArray(node) && Object.keys(node).length === 1
        ? Object.keys(node)[0]
        : null;
const argsOf = (node) => {
    const value = node[headOf(node)];
    return Array.isArray(value) ? value : [value];
};

/** Keep matching subtrees and replace divergent positions with holes. */
function commonShape(nodes) {
    const first = nodes[0];
    const key = canon(first);
    if (nodes.every((node) => canon(node) === key)) return first;

    const head = headOf(first);
    if (!head || !nodes.every((node) => headOf(node) === head)) return "_";

    const children = nodes.map(argsOf);
    if (!children.every((args) => args.length === children[0].length)) return "_";
    return { [head]: children[0].map((_, i) => commonShape(children.map((args) => args[i]))) };
}

/**
 * JSON trees with one or more S-plural collapses applied.
 *
 * A node whose arguments all share one head collapses into a single head that
 * absorbs the repeated one: `Cond[Get…, Get…]` → `CondGetS`, `Lt[Abs…, Abs…]` →
 * `LtAbsS`. The collapsed head retains the common shape of the repeated
 * arguments. If they differ and share no child structure, it leaves one hole
 * per original argument. A node's own collapse also combines with collapsed
 * children, e.g. `VecMulGetS_(SliceGetS__)`.
 */
function pluralTrees(node) {
    if (node == null || typeof node !== "object") return [];
    if (Array.isArray(node)) return pluralChildren(node);
    const head = headOf(node);
    if (!head) return [];
    const args = argsOf(node);
    const out = [];

    const heads = args.map(headOf);
    if (args.length >= 2 && heads.every((h) => h && h === heads[0])) {
        const shared = heads[0];
        const shape = commonShape(args);
        const children = headOf(shape) ? argsOf(shape) : [];
        // The S collapse absorbs the repeated head, leaving that head's own
        // argument slots. `Rotary(Neg_)` and `Rotary_` therefore collapse to
        // one `Rotary_` child (`MulRotaryS_`), not one hole per original
        // argument (`MulRotaryS__`). Per-original-argument holes are only the
        // fallback when the common shape has no child structure at all.
        const collapsed = children.length ? children : args.map(() => "_");
        const collapsedTree = { [head + shared + "S"]: collapsed };
        out.push(collapsedTree);
        if (collapsed.length >= 2 && collapsed.every((child) => canon(child) === canon(collapsed[0]))) {
            out.push(...pluralTrees(collapsedTree));
        }
        for (const plural of pluralChildren(children)) out.push({ [head + shared + "S"]: plural });
    }

    for (const children of pluralChildren(args)) out.push({ [head]: children });
    return out;
}

function pluralChildren(children) {
    let combinations = [[]];
    for (const child of children) {
        const choices = [child, ...pluralTrees(child)];
        combinations = combinations.flatMap((prefix) => choices.map((choice) => [...prefix, choice]));
    }
    // The first combination uses the original child at every position.
    return combinations.slice(1);
}

/**
 * S-plural hole regexes for a `toJSON()` tree, including successive collapses
 * and sibling combinations.
 * @param {object|string} node result of `LeanNode.toJSON()`
 * @returns {string[]} e.g. `Prob_(Cond(Get_(Add_(1)))(Get__))` → `Prob_(CondGetS__)`
 */
export function json2plural(node) {
    return [...new Set(pluralTrees(anonymize(stripBinderDomains(node))).map((tree) => json2regex(tree)))];
}

/** Generate one validated path token per base or plural pattern. */
export function json2pathPatterns(node) {
    // LeanTactic.toJSON() retains modifiers and an optional "only" beside the
    // tactic name. Project just the head for paths, including after a JSON round trip.
    if (Array.isArray(node?.modifiers)) {
        const names = Object.keys(node).filter(key => key !== 'modifiers' && key !== 'only');
        if (names.length === 1 && /^[\p{L}_][\p{L}\p{N}_']*$/u.test(names[0]))
            node = { [jsonHead(names[0])]: [] };
    }
    const patterns = [
        { regex: json2regex(node), dag: json2dag(node) },
        ...json2plural(node).map((regex) => ({ regex, dag: regex2dag(regex) })),
    ];
    // Shortest regex first; `sort` is stable, so equal lengths keep the base before its plurals.
    patterns.sort((a, b) => a.regex.length - b.regex.length);
    return patterns.map(({ regex, dag }) => {
        const path = dag2suggession(dag);
        return { regex, token: suggestionMatches(regex, path) ? path : "" };
    });
}
