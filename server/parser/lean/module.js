/**
 * Source file (`LeanModule`).
 *
 * Imply LaTeX, echo-proof tails, and `render2vue` live here with the class.
 * `strStmt` lives in `utility.js` because `base`, `args`, and `bigops` use it too.
 * Callers run with the repo root as the working directory.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { strStmt } from './utility.js';
import { LeanStatements } from './statements.js';
import { Lean } from './base.js';

const L = Lean.classes;

/**
 * Conjuncts of a `∧` chain, else null. Only splits when the source breaks a
 * line after some `∧`, unless `force` (a top-level conclusion: one conjunct
 * per line regardless of the source layout).
 * @param {unknown} node
 * @param {boolean} [force]
 */
function landMultilineConjuncts(node, force = false) {
    if (!(node instanceof L.Lean_land)) return null;
    if (force && node.isEqChain()) return null;
    const out = [];
    let multiline = false;
    const walk = (n) => {
        if (n instanceof L.Lean_land) {
            if (n.hanging_indentation) multiline = true;
            walk(n.lhs);
            walk(n.rhs);
        } else out.push(L.LeanParenthesis.peelLatex(n)); // own line: parentheses are redundant (unless a tuple / `·` section)
    };
    walk(node);
    return (multiline || force) && out.length > 1 ? out : null;
}

/**
 * LaTeX for an `imply` conclusion: a `∧` chain written on several lines renders one conjunct per line.
 * @param {any} node
 * @param {any} syntax
 */
function implyConclusionLatex(node, syntax) {
    const parts = landMultilineConjuncts(node, true);
    if (!parts) return node.toLatex ? node.toLatex(syntax) : strStmt(node);
    const rows = parts.map(
        (c, i) => `&${c.toLatex ? c.toLatex(syntax) : strStmt(c)}${i < parts.length - 1 ? ' \\land' : ''}`,
    );
    return '\\begin{align*}\n' + rows.join('\\\\\n') + '\n\\end{align*}';
}


/**
 * Imply LaTeX only: drop anonymous `have : T := ...` / `let : T := ...`
 * (implicit `this`) — typeclass/context requirements, not the mathematical statement.
 * Imply lean keeps them for inspection. Named binders stay in both.
 * @param {any[]} imply
 */
function implyDisplayStmts(imply) {
    const shown = imply.filter((st) => {
        if (!(st instanceof L.LeanLet)) return true;
        if (st.anonymous()) return false;
        // `have (i : Fin n) : P i := …` has binders but no declaration name.
        // Keep this display-only: anonymous() also controls source spacing.
        if (!(st instanceof L.LeanHave)) return true;
        const assign = st.args[0];
        if (!(assign instanceof L.LeanAssign && assign.lhs instanceof L.LeanColon)) return true;
        const head = assign.lhs.lhs;
        const binders = head instanceof L.LeanArgsSpaceSeparated ? head.args : [head];
        return !binders.every(b => b instanceof L.LeanParenthesis && b.arg instanceof L.LeanColon);
    });
    return shown.length ? shown : imply;
}

/**
 * `align*` for imply statements that start with `have`/`let`: one row per statement, and a
 * `∧` chain written on several lines contributes one row per conjunct.
 * @param {any[]} imply
 * @param {any} syntax
 */
function implyLetAlignLatex(imply, syntax) {
    const tex = (n) => (n.toLatex ? n.toLatex(syntax) : strStmt(n));
    const rows = [];
    for (const st of imply) {
        const parts = landMultilineConjuncts(st);
        if (parts) parts.forEach((c, i) => rows.push(`&${tex(c)}${i < parts.length - 1 ? ' \\land' : ''}&& `));
        else rows.push(`&${tex(st)}&& `);
    }
    return '\\begin{align*}\n' + rows.join('\\\\\n') + '\n\\end{align*}';
}

/**
 * `:=` / `:= by` / `:= calc` is a right-margin `\tag*`, same as a given name (`\tag*{$hrec$}`).
 * A term-style proof has no `by`/`calc`, but the Lean source still ends in `:=`, so keep a bare `:=`.
 * A term-style proof still gets a right-margin `:=` tag.
 * @param {string} latex
 * @param {string} by
 */
function withImplyAssignLatex(latex, by) {
    if (latex == null || latex === '') return latex;
    const word = by === 'by' ? '{\\color{#00f}by}' : by;
    const assign = by ? ` := ${word}` : ' :=';
    // Always a right-margin \tag*, same as given names.
    // Do not switch wide single-line implies to inline \quad — Body wants
    // `:= by` aligned with h₀/h₁/… tags even when the formula is long.
    return latex + `\\tag*{${assign}}`;
}


/**
 * Echo-style `:= by` proofs: `LeanTactic` may indent continuation lines (nested tactics under
 * `intro`); `LeanModule` then applies `indentText(proofInd)` to the whole string, doubling those
 * spaces and changing how the next parse groups tactics. Remove the common leading whitespace
 * from lines after the first so outer indent is applied once.
 * @param {string} s
 */
function dedentEchoProofTacticLines(s) {
    const lines = s.split('\n');
    if (lines.length < 2) return s;
    let minLead = Infinity;
    for (let i = 1; i < lines.length; i++) {
        const line = lines[i];
        if (line === '') continue;
        const lead = /^ */.exec(line);
        if (lead) minLead = Math.min(minLead, lead[0].length);
    }
    if (!Number.isFinite(minLead) || minLead === 0) return s;
    const out = [lines[0]];
    for (let i = 1; i < lines.length; i++) {
        const line = lines[i];
        if (line === '') out.push(line);
        else out.push(line.slice(minLead));
    }
    return out.join('\n');
}

function dedentEchoProofTermBlock(s) {
    const lines = s.split('\n');
    let minLead = Infinity;
    for (const line of lines) {
        if (line === '') continue;
        const lead = /^ */.exec(line);
        if (lead) minLead = Math.min(minLead, lead[0].length);
    }
    if (!Number.isFinite(minLead) || minLead === 0) return s;
    return lines.map((line) => (line === '' ? line : line.slice(minLead))).join('\n');
}

/**
 * Scan module args after `LeanAssign`/`LeanDef` with empty rhs caret: optional carets, line comments,
 * then `LeanTactic`, space-separated term, a single `LeanToken`, or `LeanFun` proof. Used for echo `:= by` serialization.
 * @param {Lean[]} moduleArgs
 * @param {number} startJ
 * @param {(s: string, indent: number) => string} indentText
 * @returns {{ cmts: Lean[], proofStr: string, endJ: number, proofIsTactic: boolean } | null}
 */
function consumeEchoAssignProofTail(moduleArgs, startJ, indentText) {
    let j = startJ;
    while (j < moduleArgs.length && moduleArgs[j] instanceof L.LeanCaret) j++;
    const cmts = [];
    while (j < moduleArgs.length && moduleArgs[j].is_comment()) {
        cmts.push(moduleArgs[j]);
        j++;
    }
    const proof = j < moduleArgs.length ? moduleArgs[j] : null;
    const proofOk =
        proof &&
        (proof instanceof L.LeanTactic ||
            proof instanceof L.LeanArgsSpaceSeparated ||
            proof instanceof L.LeanToken ||
            proof instanceof L.LeanFun ||
            proof instanceof L.LeanAngleBracket);
    if (!proofOk) return null;
    let endJ = j;
    let proofStr = String(proof);
    let proofInd = proof.indent ?? 0;
    for (const c of cmts) proofInd = Math.max(proofInd, c.indent ?? 0);
    const proofIsTactic = proof instanceof L.LeanTactic;
    if (proofIsTactic) {
        const tacticProofRaw = dedentEchoProofTacticLines(String(proof));
        let danglingStc = false;
        for (let k = 0; k < proof.args.length; k++) {
            const x = proof.args[k];
            if (x instanceof L.LeanSequentialTacticCombinator && x.arg instanceof L.LeanCaret) {
                danglingStc = true;
                break;
            }
        }
        if (danglingStc && endJ + 1 < moduleArgs.length && moduleArgs[endJ + 1] instanceof L.LeanTacticBlock) {
            endJ++;
            const ps = indentText(tacticProofRaw, proofInd);
            const tb = String(moduleArgs[endJ]);
            const join = ps.endsWith('\n') ? '' : '\n';
            proofStr = `${ps}${join}${tb}`;
        } else {
            proofStr = indentText(tacticProofRaw, proofInd);
        }
    } else {
        proofStr = indentText(dedentEchoProofTermBlock(String(proof)), proofInd);
    }
    return { cmts, proofStr, endJ, proofIsTactic };
}

/** Normalize an import path: trim, collapse space around dots, then turn remaining spaces into dots. */
function normalizeImportStr(s) {
    return s.trim().replace(/\s*\.\s*/g, '.').replace(/\s+/g, '.');
}

/** Normalize type string: collapse spaces, fix bracket interior spacing to match Lean source e.g. [n, n]. */
function normalizeTypeStr(s) {
    return s
        .trim()
        .replace(/\s+/g, ' ')
        .replace(/\[\s+/g, '[')
        .replace(/\s+\]/g, ']');
}

/** Remove a two-space indent from each line. */
function unindentTwo(s) {
    return s.replace(/^  /gm, '');
}

/** Normalize instImplicit to `"[NeZero (l : ℕ)]"`, not `"[ NeZero ( l  ℕ)]"`. */
function normalizeInstImplicit(s) {
    if (!s || !s.trim()) return s;
    return s
        .split('\n')
        .map((line) =>
            line
                .trim()
                .replace(/\s{2,}/g, ' ')
                .replace(/\[\s+/g, '[')
                .replace(/\s+\]/g, ']')
                .replace(/\(\s+/g, '(')
                .replace(/\s+\)/g, ')'),
        )
        .join('\n');
}

/**
 * Handles LeanBracket contents as LeanArgsCommaSeparated, LeanArgsSpaceSeparated, or LeanToken.
 */
function extractAttribute(attr) {
    if (!attr) return null;
    let a = attr.arg;
    if (a instanceof L.LeanArgsSpaceSeparated) {
        const bracket = a.args.find((x) => x instanceof L.LeanBracket);
        a = bracket || null;
    }
    if (!a || !(a instanceof L.LeanBracket)) return null;
    a = a.arg;
    // Spaces belong to one attribute (e.g. local instance or simp priority).
    if (a instanceof L.LeanArgsCommaSeparated)
        return a.args.map((x) => strStmt(x)).filter(Boolean);
    if (a instanceof L.LeanToken || a instanceof L.LeanArgsSpaceSeparated) return [strStmt(a)];
    return null;
}

/**
 * `(hS : StochasticIrreducible P)` / `(h₁ : Measurable Y)` — a hypothesis-named binder whose
 * type is a predicate application (capitalized head, not a known type former). `isProp` cannot
 * see the declaration of such predicates, so naming / `IsFoo` decides.
 * Also: any `Is[A-Z]…` head (`IsPolicyTrajectory`, `IsEmpty`, …) counts as Prop regardless of
 * the binder name.
 * @param {Lean} name
 * @param {Lean} type
 */
function looksLikeClassHypothesis(name, type) {
    if (!(name instanceof L.LeanToken)) return false;
    let head = type instanceof L.LeanArgsSpaceSeparated ? type.args[0] : type;
    if (head instanceof L.LeanProperty && head.rhs instanceof L.LeanToken) head = head.rhs;
    if (!(head instanceof L.LeanToken) || !/^[A-Z]/.test(head.text)) return false;
    // Well-known Prop-valued predicates: a hypothesis whatever the binder is called
    // (`(mono : Monotone t)`, `(f_mono : Monotone f)`).
    if (/^(Monotone|Antitone|StrictMono|StrictAnti|MonotoneOn|AntitoneOn|StrictMonoOn|StrictAntiOn|Summable|HasSum|Continuous|ContinuousOn|ContinuousAt|Differentiable|DifferentiableOn|DifferentiableAt|HasDerivAt|Integrable|IntegrableOn|Measurable|AEMeasurable|StronglyMeasurable|AEStronglyMeasurable|Injective|Surjective|Bijective|Tendsto|Nonempty|Convex|ConvexOn|ConcaveOn|IsCompact|IsOpen|IsClosed|Pairwise|Irreducible|Prime|Even|Odd|Squarefree|Coprime|IsUnit)$/.test(head.text))
        return true;
    // Mathlib-style `IsFoo` predicates are Prop (`IsPolicyTrajectory`, `IsEmpty`, …),
    // whatever the binder is called — not only the few `Is*` names on the whitelist above.
    if (/^Is[A-Z]/.test(head.text))
        return true;
    // Otherwise rely on the naming convention: `h`, `h₁`, `hf`, `hmono`, `hμ`, …
    if (!/^h/u.test(name.text)) return false;
    return !/^(Type|Sort|Prop|Fin|Set|Finset|Multiset|List|Array|Vector|Matrix|Tensor|Measure|MeasurableSpace|Option|Nat|Int|Real|Complex|Bool|String|Prod|Sum|Sigma|Subtype|Filter|EuclideanSpace|PMF|ProbabilityMeasure|FiniteMeasure)$/.test(head.text);
}

/**
 * Explicit binder `(h : T)` / multiline `(h : Head\n  arg)`.
 * Multiline parses as `Parenthesis(ArgsIndented(Colon(h, Head), rest))` — not a bare `Colon`.
 * @returns {{ colon: import('./base.js').Lean, prop: import('./base.js').Lean, propLatex: (syntax: object) => string } | null}
 */
function explicitBinderParts(paren) {
    const arg = paren.arg;
    if (arg instanceof L.LeanColon) {
        return {
            colon: arg,
            prop: arg.rhs,
            propLatex: (syntax) => arg.rhs.toLatex(syntax),
        };
    }
    // `(hφ : StronglyMeasurable\n  (fun z => …))`
    if (arg instanceof L.LeanArgsIndented && arg.lhs instanceof L.LeanColon) {
        const colon = arg.lhs;
        const head = colon.rhs;
        return {
            colon,
            // Classification uses the head (`StronglyMeasurable`); LaTeX joins the continuation.
            prop: head,
            propLatex: (syntax) => `${head.toLatex(syntax)}\\ ${arg.rhs.toLatex(syntax)}`,
        };
    }
    return null;
}

/**
 * `(f : S → α)`: a function-valued data argument (codomain is a type), not a hypothesis.
 * `Lean_rightarrow.isProp` defaults undeclared tokens to `Prop`, which misfiles such binders
 * as givens while `(n : ℕ)` stays explicit.
 * @param {Lean} type
 * @param {Record<string, unknown>} vars
 * @param {Set<string>} typeVars
 */
function looksLikeDataArrow(type, vars, typeVars) {
    if (!(type instanceof L.Lean_rightarrow)) return false;
    let cod = type;
    while (cod instanceof L.Lean_rightarrow) cod = cod.rhs;
    if (!(cod instanceof L.LeanToken)) return false;
    const t = cod.text;
    if (vars[t] === 'Prop') return false;
    return typeVars.has(t) ||
        /^(ℕ|ℤ|ℚ|ℝ|ℂ|Bool|Prop|Type|Nat|Int|Rat|Real|Complex|ENNReal|NNReal|EReal)$/u.test(t);
}

/**
 * Escape characters that are special in LaTeX.
 * @param {string} token
 */
function escapeSpecials(token) {
    // Lone "_" (anonymous binder) must be "\\_" — raw "\\tag*{$_$}" makes KaTeX treat "_" as subscript.
    if (token === "_") return "\\_";
    return token.replace(/^(_*)([^\W_]\w*?)_(.+)/, (_m, lead, head, tail) => {
        const escTail = tail.replace(/[{}_]/g, (c) => `\\${c}`);
        const escLead = lead.replace(/_/g, '\\_');
        return !lead && head.length === 1 ? `${head}_{${escTail}}` : `${escLead}${head}\\_${escTail}`;
    });
}

/**
 * Wrap a name as a right-margin LaTeX tag.
 * @param {string} tag
 */
function latexTag(tag) {
    return tag
        .split('.')
        .map((t) => escapeSpecials(t))
        .join('.');
}

/**
 * Set a nested field. The last path segment is the value.
 * @param {Record<string, unknown>} data
 * @param {string[]} segs
 */
function setItemFromPath(data, segs) {
    if (segs.length === 1) {
        data[segs[0]] = segs[0];
        return;
    }
    const value = segs[segs.length - 1];
    const keys = segs.slice(0, -1);
    /** @type {Record<string, unknown>} */
    let cur = data;
    for (let i = 0; i < keys.length; i++) {
        const k = keys[i];
        if (i === keys.length - 1) {
            cur[k] = value;
            return;
        }
        if (cur[k] == null || typeof cur[k] !== 'object') cur[k] = {};
        cur = /** @type {Record<string, unknown>} */ (cur[k]);
    }
}

/**
 * Push one binding row onto a binder list.
 * @param {unknown[][]} vars
 * @param {import('../lean.js').Lean} lhs
 * @param {import('../lean.js').Lean} rhs
 */
function arrayPushVars(vars, lhs, rhs) {
    if (lhs instanceof L.LeanToken) {
        /** @type {import('../lean.js').Lean[]} */
        let args = [lhs, rhs];
        while (args.length && args[args.length - 1] instanceof L.Lean_rightarrow) {
            const end = args[args.length - 1];
            args.splice(args.length - 1, 1, end.lhs, end.rhs);
        }
        vars.push(args);
    } else if (lhs instanceof L.LeanArgsSpaceSeparated) {
        for (const sub of lhs.args) arrayPushVars(vars, sub, rhs);
    }
}

/**
 * @param {unknown[]} implicit
 */
function parseVars(implicit) {
    const vars = [];
    // `{S : Type*} [Fintype S]` on one line arrives as a single space-separated node
    const flat = [];
    for (const b of implicit) {
        if (b instanceof L.LeanArgsSpaceSeparated) flat.push(...b.args);
        else flat.push(b);
    }
    for (const brace of flat) {
        if (brace instanceof L.LeanBrace) {
            const colon = brace.arg;
            if (colon instanceof L.LeanColon) arrayPushVars(vars, colon.lhs, colon.rhs);
        }
    }
    /** @type {Record<string, unknown>} */
    const kwargs = {};
    for (const v of vars) {
        const segs = v.map((a) => strStmt(a));
        setItemFromPath(kwargs, segs);
    }
    return kwargs;
}

function collectRandomVarNames(binderRoots) {
    const nodes = [];
    const gather = (n) => {
        if (!n || typeof n !== 'object') return;
        nodes.push(n);
        if (Array.isArray(n.args)) for (const k of n.args) gather(k);
    };
    for (const r of binderRoots) gather(r);

    /** @type {Map<string, string>} measure name -> domain text */
    const measures = new Map();
    for (const n of nodes) {
        if (!(n instanceof L.LeanBrace)) continue;
        const cols = [];
        const a = n.arg;
        if (a instanceof L.LeanColon) cols.push(a);
        else if (a instanceof L.LeanArgsSpaceSeparated)
            for (const c of a.args) if (c instanceof L.LeanColon) cols.push(c);
        for (const col of cols) {
            const rhs = col.rhs.peelGroup();
            if (rhs.headIs('Measure') && rhs instanceof L.LeanArgsSpaceSeparated
                && rhs.args.length >= 2) {
                const dom = strStmt(rhs.args[1].peelGroup()).trim();
                if (dom) measures.set(strStmt(col.lhs).trim(), dom);
            }
        }
    }
    const probMeasureApp = (n0) => {
        const a = n0?.peelGroup?.() ?? n0;
        if (!(a instanceof L.LeanArgsSpaceSeparated) || a.args.length < 2) return null;
        // `IsFiniteMeasure π` (condExp / Integrable lemmas) establishes the same sample
        // space as `IsProbabilityMeasure` / `PSpace` for RV binder detection.
        if (
            !a.headIs('IsProbabilityMeasure') &&
            !a.headIs('IsFiniteMeasure') &&
            !a.headIs('PSpace')
        ) return null;
        return a.args[1];
    };

    const probDomains = new Set();
    const addProbMeasure = (measureName) => {
        if (measureName == null) return;
        const m = strStmt(measureName.peelGroup()).trim();
        if (measures.has(m)) probDomains.add(measures.get(m));
    };
    for (const n of nodes) {
        if (n instanceof L.LeanBracket) {
            addProbMeasure(probMeasureApp(n.arg));
        } else if (n instanceof L.LeanParenthesis && n.arg instanceof L.LeanColon) {
            addProbMeasure(probMeasureApp(n.arg.rhs));
        }
    }
    // `{M : Model Θ S A}`: `M θ` coerces to a probability measure on the trajectory
    // space `ℕ → ℝ × S × A` (PolicyGradient.Model.instCoeFun), so an indexed family
    // `{r : ℕ → (ℕ → ℝ × S × A) → α}` is a random variable without a `PSpace` binder.
    for (const n of nodes) {
        if (!(n instanceof L.LeanParenthesis) && !(n instanceof L.LeanBrace)) continue;
        const cols = [];
        const a = n.arg;
        if (a instanceof L.LeanColon) cols.push(a);
        else if (a instanceof L.LeanArgsSpaceSeparated)
            for (const c of a.args) if (c instanceof L.LeanColon) cols.push(c);
        for (const col of cols) {
            const ty = col.rhs.peelGroup();
            if (!(ty instanceof L.LeanArgsSpaceSeparated) || ty.args.length < 4 || !ty.headIs('Model')) continue;
            const S = strStmt(ty.args[ty.args.length - 2].peelGroup()).trim();
            const A = strStmt(ty.args[ty.args.length - 1].peelGroup()).trim();
            if (S && A) probDomains.add(`ℕ → ℝ × ${S} × ${A}`);
        }
    }
    // Same trajectory space when there is no `Model` binder: it appears as the last
    // domain of `{r : ℕ → (ℕ → ℝ × S × A) → α}` (Measurable.of.All_Eq, etc.).
    const trajectoryDomainText = (typeNode) => {
        if (typeNode == null) return null;
        const t = strStmt(typeNode.peelGroup()).trim();
        return /^ℕ → ℝ × \S+ × \S+$/u.test(t) ? t : null;
    };
    for (const n of nodes) {
        if (!(n instanceof L.LeanParenthesis) && !(n instanceof L.LeanBrace)) continue;
        const cols = [];
        const a = n.arg;
        if (a instanceof L.LeanColon) cols.push(a);
        else if (a instanceof L.LeanArgsSpaceSeparated)
            for (const c of a.args) if (c instanceof L.LeanColon) cols.push(c);
        for (const col of cols) {
            const ty = col.rhs.peelGroup();
            if (!(ty instanceof L.Lean_rightarrow)) continue;
            let last = ty;
            while (last.rhs.peelGroup() instanceof L.Lean_rightarrow) last = last.rhs.peelGroup();
            const traj = trajectoryDomainText(last.lhs);
            if (traj) probDomains.add(traj);
        }
    }

    /** Pi `→` (indexed families `ℕ → Ω → S`). */
    const isArrow = (n) => n instanceof L.Lean_rightarrow;

    /** @type {Set<string>} */
    const rvs = new Set();
    for (const n of nodes) {
        if (!(n instanceof L.LeanParenthesis) && !(n instanceof L.LeanBrace)) continue;
        const cols = [];
        const a = n.arg;
        if (a instanceof L.LeanColon) cols.push(a);
        else if (a instanceof L.LeanArgsSpaceSeparated)
            for (const c of a.args) if (c instanceof L.LeanColon) cols.push(c);
        for (const col of cols) {
            const ty = col.rhs.peelGroup();
            if (!isArrow(ty)) continue;
            // `X : Ω → S`, or an indexed family `s : ℕ → Ω → S`
            // (the last domain before the codomain is Ω). Not `V : ℕ → S → ℝ`.
            let last = ty;
            while (isArrow(last.rhs.peelGroup())) last = last.rhs.peelGroup();
            const dom = strStmt(ty.lhs.peelGroup()).trim();
            if (!probDomains.has(dom) && !probDomains.has(strStmt(last.lhs.peelGroup()).trim())) continue;
            const addNames = (x) => {
                const y = x.peelGroup();
                if (y instanceof L.LeanToken) rvs.add(y.text);
                else if (y instanceof L.LeanArgsSpaceSeparated) y.args.forEach(addNames);
            };
            addNames(col.lhs);
        }
    }
    return rvs;
}

/**
 * Mark a sequence of statements in order: a top-level `let q := …` hides `q`
 * for every following statement (the shared `letBound` frame accumulates).
 * @param {unknown[]} stmts
 * @param {Set<string>} rvNames
 */
function markRandomVarSequence(stmts, rvNames) {
    const letBound = [];
    for (const st of stmts) st.markRandomVarNames(rvNames, letBound);
}

function zipped(a, b) {
    const n = Math.min(a.length, b.length);
    /** @type {[T, U][]} */
    const out = [];
    for (let i = 0; i < n; ++i) out.push([a[i], b[i]]);
    return out;
}

function buildLetBindings(implyStmts) {
    const bindings = {};
    if (!implyStmts.length) return bindings;
    for (const stmt of implyStmts) {
        if (!(stmt instanceof L.LeanLet)) continue;
        const arg = stmt.arg;
        if (!arg) continue;
        let nameNode = null;
        let rhsNode = null;
        if (arg instanceof L.LeanAssign) {
            if (arg.lhs instanceof L.LeanColon) {
                nameNode = arg.lhs.lhs;
                rhsNode = arg.rhs;
            } else {
                nameNode = arg.lhs;
                rhsNode = arg.rhs;
            }
        } else if (arg instanceof L.LeanColon && arg.rhs instanceof L.LeanAssign) {
            nameNode = arg.rhs.lhs;
            rhsNode = arg.rhs.rhs;
        }
        if (nameNode && rhsNode) {
            const name = strStmt(nameNode).trim();
            if (name) bindings[name] = rhsNode;
        }
    }
    return bindings;
}

function leanModuleMergeProof(proof, echo, syntax = {}) {
    let list = proof.args;
    if (list[0] instanceof L.LeanLineComment && list[0].text === 'proof') list = list.slice(1);
    list = list.filter((s) => !(s instanceof L.LeanCaret));

    const statements = [];
    for (const s of list) statements.push(...s.split(syntax));

    const code = [];
    let last = [];
    // Separator inserted BEFORE each statement in `last` (' ' for the rhs of a
    // same-line `<;>` chain, '\n' otherwise).
    let seps = [];
    let nextSep = '\n';
    // Goal LaTeX captured by an inline `<;> echo ⊢` marker for the open step.
    let inlineLatex;

    const echoLatex = (echoNode) => echoNode.echoLatex ?? null;
    const echoStruct = (echoNode) => echoNode?.searchStruct ?? null;
    // A same-line `<;> echo ⊢` combinator (newlineBehind === false) is a goal
    // snapshot INSIDE one source line, e.g. `split_ifs <;> echo ⊢ <;> first | …`:
    // it must not become its own step nor print its marker text. The surrounding
    // chain is glued onto one step and the snapshot is attached as its LaTeX.
    const isInlineEchoMark = (stmt, echoNode) =>
        !!echoNode
        && stmt instanceof L.LeanSequentialTacticCombinator
        && stmt.newlineBehind === false;

    if (echo) {
        for (const stmt of statements) {
            const echoNode = stmt.getEcho();
            if (isInlineEchoMark(stmt, echoNode)) {
                if (inlineLatex === undefined || inlineLatex === null)
                    inlineLatex = echoLatex(echoNode);
                nextSep = ' ';
            } else if (echoNode) {
                code.push([last, inlineLatex !== undefined ? inlineLatex : echoLatex(echoNode), seps, echoStruct(echoNode)]);
                last = [];
                seps = [];
                nextSep = '\n';
                inlineLatex = undefined;
            } else {
                seps.push(nextSep);
                last.push(stmt);
                nextSep = '\n';
            }
        }
    } else {
        for (const stmt of statements) {
            if (stmt instanceof L.LeanLet || stmt instanceof L.LeanTactic) {
                last.push(stmt);
                code.push([last, null, seps]);
                last = [];
            } else last.push(stmt);
        }
    }
    if (last.length) {
        // Trailing statements without an `echo` stay lean-only (CM source).
        // Do not synthesize Def-style latex from a bare `calc` AST — that painted
        // colorbox overlays on calc source when Body expected no echo (e.g.
        // Hyperreal.All_EqMul_Deriv_Mul_Deriv… final T·u_xx calc).
        const finalLatex = inlineLatex !== undefined ? inlineLatex : null;
        code.push([last, finalLatex, seps, null]);
    }

    return code.map(([stmts, latex, ss, struct]) => {
        let text = '';
        stmts.forEach((st, i) => {
            text += (i === 0 ? '' : (ss && ss[i] ? ss[i] : '\n')) + strStmt(st);
        });
        const step = {lean: unindentTwo(text), latex};
        if (struct != null) step.struct = struct;
        return step;
    });
}

/** True for a local `open … in` / `attribute … in` wrapper that binds the following command. */
function isLocalWrapper(node) {
    return (
        (node instanceof L.LeanOpen || node instanceof L.LeanAttribute) &&
        Boolean(node.local)
    );
}

/** Source prefix of a local wrapper, before its attached command, ending in ` in`. */
function localWrapperPrefix(node) {
    if (node instanceof L.LeanOpen)
        return `${node.operator} ${strStmt(node.args[0])} in`;
    if (node instanceof L.LeanAttribute)
        return `attribute ${strStmt(node.args[0])} in`;
    return strStmt(node);
}

/** Command bound by a local wrapper: last non-comment, non-caret child. */
function localWrapperTarget(node) {
    const children = node.args || [];
    for (let i = children.length - 1; i > 0; i--) {
        const child = children[i];
        if (
            child instanceof L.LeanCaret ||
            child instanceof L.LeanLineComment ||
            child instanceof L.LeanBlockComment
        )
            continue;
        return child;
    }
    return null;
}

/** Whether a local-wrapper chain ends in a `LeanLemma`. */
function localWrapperWrapsLemma(node) {
    const target = localWrapperTarget(node);
    if (!target) return false;
    return isLocalWrapper(target) ? localWrapperWrapsLemma(target) : target instanceof L.LeanLemma;
}

function leanModuleRender2vue(mod, echo, modify = null, syntax = {}, opts = {}) {
    if (!echo) mod.relocate_last_comment();
    // `opts.proof === false` omits proof construction: the initial lemma page sends
    // `proof: null` and the client fetches proofs from `request/proof` on demand.
    const withProof = opts?.proof !== false;
    const $import = [];
    const open = [];
    const set_option = [];
    const declaration = [];
    const lemma = [];
    const date = {};
    const error = [];
    let comment = null;
    let commentLines = 0;

    // Local `open … in` / `attribute … in` belongs to the following command: a wrapped
    // lemma renders as that lemma with a `wrapper` prefix, while wrapped non-lemma
    // commands keep the combined command text in `declaration`.
    const args = [];
    const lemmaWrappers = new Map();
    const flattenLemmaWrapper = (node, prefixes) => {
        const next = [...prefixes, localWrapperPrefix(node)];
        for (const child of (node.args || []).slice(1)) {
            if (isLocalWrapper(child)) flattenLemmaWrapper(child, next);
            else {
                if (child instanceof L.LeanLemma) lemmaWrappers.set(child, next.join('\n'));
                args.push(child);
            }
        }
    };
    for (const stmt of mod.args) {
        if (isLocalWrapper(stmt) && localWrapperWrapsLemma(stmt)) flattenLemmaWrapper(stmt, []);
        else args.push(stmt);
    }
    for (let idx = 0; idx < args.length; idx++) {
        const stmt = args[idx];
        if (stmt instanceof L.LeanImport)
            $import.push(normalizeImportStr(strStmt(stmt.arg)));
        else if (stmt instanceof L.LeanLemma) {
            const wrapper = lemmaWrappers.get(stmt) ?? null;
            let assignment = stmt.assignment instanceof L.LeanAssign ? stmt.assignment : null;

            let assignIdx = -1;
            if (!assignment) {
                let proofStart = args.length;
                for (let k = idx + 1; k < args.length; k++) {
                    const x = args[k];
                    if (x instanceof L.LeanLineComment && x.text === 'proof') {
                        proofStart = k;
                        break;
                    }
                    if (x instanceof L.LeanTactic) {
                        proofStart = k;
                        break;
                    }
                }
                for (let j = idx + 1; j < proofStart; j++) {
                    const cand = args[j];
                    if (cand instanceof L.LeanAssign) {
                        const lhs = cand.lhs;
                        if (lhs instanceof L.LeanLet) continue;
                        assignment = cand;
                        assignIdx = j;
                    }
                }
                if (!assignment) {
                    for (let j = idx + 1; j < args.length; j++) {
                        const cand = args[j];
                        if (cand instanceof L.LeanAssign) {
                            assignment = cand;
                            assignIdx = j;
                            break;
                        }
                    }
                }
            }
            if (assignment instanceof L.LeanAssign) {
                const accessibility = stmt.accessibility;
                let innerAssign = assignment;
                while (innerAssign.lhs instanceof L.LeanAssign) innerAssign = innerAssign.lhs;
                let declspec = innerAssign.lhs;
                while (declspec instanceof L.LeanAssign) declspec = declspec.lhs;
                let flatInstImplicit = [];
                let flatExplicit = '';
                let flatGiven = null;

                let flatImplyStmts = [];
                let flatRvNames = new Set();
                if (assignIdx >= 0) {
                    let firstAssign = assignIdx;
                    for (let k = idx + 1; k < assignIdx; k++) {
                        if (args[k] instanceof L.LeanAssign) {
                            firstAssign = k;
                            break;
                        }
                    }
                    // semantic pass: random-variable names + free-occurrence
                    // marking, before any given/imply latex is generated
                    const flatBinderNodes = args.slice(idx + 1, firstAssign);
                    flatRvNames = collectRandomVarNames(flatBinderNodes);
                    for (const s of flatBinderNodes) s.markRandomVarNames(flatRvNames);
                    for (let k = idx + 1; k < firstAssign; k++) {
                        const s = args[k];
                        if (s instanceof L.LeanLet) {
                            flatImplyStmts.push(s);
                        }
                    }
                    for (let k = idx + 1; k < firstAssign; k++) {
                        const s = args[k];
                        if (s instanceof L.LeanBracket) {
                            flatInstImplicit.push(strStmt(s));
                            continue;
                        }
                        const collectParenColons = (/** @type {*} */ n) => {
                            if (!n) return;
                            if (n instanceof L.LeanParenthesis && n.arg instanceof L.LeanColon) {
                                const col = n.arg;
                                if (col.lhs && col.rhs) {
                                    if (flatGiven === null) flatGiven = [];
                                    flatGiven.push({
                                        lean: `(${strStmt(col.lhs).trim()} : ${normalizeTypeStr(strStmt(col.rhs))})`,
                                        latex: col.toLatex ? col.toLatex(syntax) : null,
                                    });
                                }
                                return;
                            }
                            const a = n.args ?? (n.lhs != null && n.rhs != null ? [n.lhs, n.rhs] : []);
                            for (const child of a) collectParenColons(child);
                        };
                        if (s instanceof L.LeanParenthesis && s.arg instanceof L.LeanColon) {
                            collectParenColons(s);
                            continue;
                        }
                        if (s instanceof L.LeanArgsSpaceSeparated || s instanceof L.LeanArgsNewLineSeparated) {
                            collectParenColons(s);
                            continue;
                        }
                        if (s instanceof L.LeanColon && s.lhs) {
                            const lb = s.lhs;
                            if (lb instanceof L.LeanBracket) {
                                const inner = lb.arg;
                                const lhsStr = inner ? strStmt(inner).trim() : strStmt(lb).trim();
                                const rhsStr = s.rhs ? strStmt(s.rhs).trim() : '';
                                const parts = lhsStr.split(/\s+/).filter(Boolean);
                                const varPart = parts.length > 1 ? parts[parts.length - 1] : parts[0] || '';
                                const headPart = parts.length > 1 ? parts.slice(0, -1).join(' ') : lhsStr;
                                const repr =
                                    rhsStr && varPart
                                        ? `[${headPart} (${varPart} : ${rhsStr})]`
                                        : `[${lhsStr}${rhsStr ? ` : ${rhsStr}` : ''}]`;
                                flatInstImplicit.push(repr);
                            } else if (lb instanceof L.LeanParenthesis || (lb instanceof L.LeanColon && lb.rhs)) {
                                if (s.rhs instanceof L.LeanStatements || s.rhs instanceof L.LeanArgsNewLineSeparated) {
                                    const inner = lb;
                                    if (inner instanceof L.LeanColon && inner.lhs && inner.rhs) {
                                        const innerLhs = inner.lhs;
                                        if (innerLhs instanceof L.LeanParenthesis && inner.rhs) {
                                            if (flatGiven === null) flatGiven = [];
                                            const varPart = strStmt(
                                                innerLhs.arg
                                            ).trim();
                                            const typePart = normalizeTypeStr(strStmt(inner.rhs));
                                            flatGiven.push({
                                                lean: `(${varPart} : ${typePart})`,
                                                latex: inner.toLatex ? inner.toLatex(syntax) : null,
                                            });
                                        }
                                    }
                                } else {
                                    if (flatGiven === null) flatGiven = [];
                                    let leanStr;
                                    if (lb instanceof L.LeanParenthesis && s.rhs) {
                                        const varPart = strStmt(lb.arg).trim();
                                        const typePart = normalizeTypeStr(strStmt(s.rhs));
                                        leanStr = `(${varPart} : ${typePart})`;
                                    } else {
                                        leanStr = strStmt(s).trim();
                                        if (lb instanceof L.LeanParenthesis && !leanStr.startsWith('('))
                                            leanStr = '(' + leanStr;
                                    }
                                    if (leanStr.includes('-- imply'))
                                        leanStr = leanStr.replace(/\s*--\s*imply.*$/, '').trim();
                                    flatGiven.push({ lean: leanStr, latex: s.toLatex ? s.toLatex(syntax) : null });
                                }
                            }
                        }
                    }
                    if (flatGiven && flatGiven.length > 0) {
                        const lines = flatGiven.map((g) => g.lean);
                        lines[lines.length - 1] += ' :';
                        flatExplicit = lines.join('\n');
                        flatGiven = null;
                    }
                }
                let useSimpleDeclspec = false;
                if (declspec instanceof L.LeanColon) {
                    const rhsColon = declspec.rhs;
                    const rhsArgs = rhsColon.args?? null;
                    const isImplyList =
                        rhsArgs &&
                        Array.isArray(rhsArgs) &&
                        rhsArgs.length > 0 &&
                        (rhsArgs[0] instanceof L.LeanLineComment ||
                            rhsArgs[0] instanceof L.LeanLet ||
                            rhsColon instanceof L.LeanArgsSpaceSeparated ||
                            rhsColon instanceof L.LeanStatements ||
                            rhsColon instanceof L.LeanArgsNewLineSeparated);
                    if (!rhsColon || !rhsArgs || !isImplyList) {
                        if (
                            assignment.lhs &&
                            (typeof assignment.lhs.toLatex === 'function' || flatImplyStmts.length > 0)
                        ) {
                            useSimpleDeclspec = true;
                        } else {
                            error.push({
                                code: strStmt(declspec),
                                line: 0,
                                info: 'lemma colon rhs must have args (LeanArgsSpaceSeparated)',
                                type: 'linter',
                            });
                            continue;
                        }
                    }
                }
                if (declspec instanceof L.LeanColon && !useSimpleDeclspec) {
                    const rhsColon = declspec.rhs;
                    let attribute = extractAttribute(stmt.attribute);
                    let imply =  rhsColon.args.slice()
                    if (imply[0] instanceof L.LeanLineComment && imply[0].text === 'imply') imply.shift();
                    // semantic pass: random variables are explicit binders on a
                    // probability-space domain; mark their free occurrences in
                    // the signature propositions and the imply statements
                    const rvNames = collectRandomVarNames([declspec.lhs]);
                    // Always run: `.map` argument detection marks random
                    // variables even when no PSpace hypothesis is present.
                    declspec.lhs.markRandomVarNames(rvNames);
                    markRandomVarSequence(imply, rvNames);
                    const proof0 = innerAssign.rhs;
                    const by = proof0 instanceof L.LeanBy? 'by' : proof0 instanceof L.LeanCalc ? 'calc' : '';
                    const implyLean = unindentTwo(imply.map((s) => strStmt(s)).join('\n'));
                    const implyShown = implyDisplayStmts(imply);
                    let implyLatex;
                    if (implyShown.length > 1 && implyShown[0] instanceof L.LeanLet)
                        implyLatex = implyLetAlignLatex(implyShown, syntax);
                    else
                        implyLatex = implyShown.map(st => implyConclusionLatex(st, syntax)).join('\n');
                    const assignSuffix = ' :=' + (by ? ` ${by}` : '');

                    const implyOut = { lean: implyLean + assignSuffix, latex: withImplyAssignLatex(implyLatex, by) };
                    declspec = declspec.lhs;
                    let collectedExplicit = null;
                    let name;
                    if (declspec instanceof L.LeanToken || declspec instanceof L.LeanProperty) {
                        name = declspec;
                        declspec = [];
                    } else if (
                        declspec &&
                        declspec.args &&
                        declspec.args.length >= 2 &&
                        !(declspec.args[0] && declspec.args[0] instanceof L.LeanParenthesis)
                    ) {
                        const dargs = declspec.args;
                        name = dargs[0];
                        // one-line signature `name [A] {x : T} (h : P) :` puts the binders themselves in `dargs`
                        // (a multi-line one wraps them in one container, `LeanArgsNewLineSeparated`, …);
                        // `[A].args` / `{x}.args` is the bracket content, not a binder list.
                        // (A one-line `name (x : T) [A] :` keeps the old lenient reading: an instance after an
                        // explicit binder would be rejected by the `given` check below.)
                        const d1 = dargs[1];
                        const isBinder = d1 instanceof L.LeanBracket || d1 instanceof L.LeanBrace;
                        const binders = d1 && !isBinder && d1.args ? d1.args : (isBinder || dargs.length > 2 ? dargs.slice(1) : []);
                        declspec = binders;
                    } else if (declspec && (declspec.lhs != null || declspec.args)) {
                        const collectParens = n => {
                            if (!n) return [];
                            if (n instanceof L.LeanParenthesis) return [n];
                            const a = n.args ?? (n.lhs != null && n.rhs != null ? [n.lhs, n.rhs] : []);
                            return a.flatMap(collectParens);
                        };
                        const parens = collectParens(declspec);
                        if (parens.length > 0) {
                            const lines = parens.map((p) => {
                                const arg = p.arg;
                                if (arg instanceof L.LeanColon && arg.lhs && arg.rhs)
                                    return `(${strStmt(arg.lhs).trim()} : ${normalizeTypeStr(strStmt(arg.rhs))})`;
                                return strStmt(p);
                            });
                            if (lines.length) lines[lines.length - 1] += ' :';
                            collectedExplicit = lines;
                        }
                        name = stmt.assignment;
                        declspec = [];
                    } else {
                        name = stmt.assignment;
                        declspec = [];
                    }
                    const instImplicit = [];
                    const implicit = [];
                    let explicit = [];
                    let given = null;
                    let default_ = [];
                    const decidables = [];
                    const typeVars = new Set();
                    const declList = declspec;
                    for (let i = 0; i < declList.length; ++i) {
                        const st = declList[i];
                        // `lemma name {a : T} {s t : S}` followed by indented binder lines:
                        // the continuation is a `LeanArgsIndented` / `LeanArgsNewLineSeparated`
                        // container. Unwrap it so the `-- given` comment and the given
                        // binders inside are classified like binders written on their own lines.
                        if (st instanceof L.LeanArgsIndented || st instanceof L.LeanArgsNewLineSeparated) {
                            const parts = st.args ?? [st.lhs, st.rhs].filter((x) => x != null);
                            declList.splice(i, 1, ...parts);
                            --i;
                            continue;
                        }
                        if (st instanceof L.LeanBracket) {
                            instImplicit.push(strStmt(st));
                            const ia = st.arg;
                            if (ia instanceof L.LeanArgsSpaceSeparated && ia.args.length === 2) {
                                const [l, r] = ia.args;
                                if (l instanceof L.LeanToken && l.text === 'Decidable' && r instanceof L.LeanToken)
                                    decidables.push(strStmt(r));
                            }
                            // `[Fintype S]`, `[NormedAddCommGroup α]`: class arguments are types
                            if (ia instanceof L.LeanArgsSpaceSeparated && ia.args[0] instanceof L.LeanToken && ia.args[0].text !== 'Decidable') {
                                for (const a of ia.args.slice(1))
                                    if (a instanceof L.LeanToken) typeVars.add(a.text);
                            }
                        } else if (st instanceof L.LeanBrace) {
                            st.toLatex(syntax);
                            implicit.push(st);
                        } else if (st instanceof L.LeanArgsSpaceSeparated) {
                            if (st.args.some((a) => a instanceof L.LeanParenthesis)) {
                                declList.splice(i, 1, ...st.args);
                                --i;
                            } else if (st.args[0] instanceof L.LeanBracket) {
                                instImplicit.push(strStmt(st));
                                for (const b of st.args) {
                                    const ia = b instanceof L.LeanBracket ? b.arg : null;
                                    if (ia instanceof L.LeanArgsSpaceSeparated && ia.args[0] instanceof L.LeanToken && ia.args[0].text !== 'Decidable') {
                                        for (const a of ia.args.slice(1))
                                            if (a instanceof L.LeanToken) typeVars.add(a.text);
                                    }
                                }
                            }
                            else if (st.args[0] instanceof L.LeanBrace) implicit.push(st);
                            else
                                error.push({
                                    code: strStmt(st),
                                    line: 0,
                                    info: `lemma ${strStmt(name)} is not well-defined`,
                                    type: 'linter',
                                });
                        } else if (st instanceof L.LeanLineComment) {
                            if (st.text === 'given') {
                                given = i + 1;
                                break;
                            }
                            if (implicit.length) implicit.push(strStmt(st));
                            else instImplicit.push(strStmt(st));
                        } else if (st instanceof L.LeanParenthesis) {
                            const inner = st.arg;
                            if (inner instanceof L.LeanColon) {
                                declList.splice(
                                    i,
                                    0,
                                    new L.LeanLineComment('given', st.indent, st.parent),
                                );
                                if (modify) modify.value = true;
                                ++i;
                            }
                            given = i;
                            break;
                        }
                    }
                    let givenOut = null;
                    if (given !== null) {
                        let givenSlice = declList.slice(given);
                        const latex = [];
                        let givenStart = null;
                        let givenStop = null;
                        let vars = null;
                        for (var i = 0; i < givenSlice.length; i++) {
                            const st = givenSlice[i];
                            if (st instanceof L.LeanParenthesis) {
                                const parts = explicitBinderParts(st);
                                if (parts) {
                                    const {colon, prop, propLatex} = parts;
                                    if (vars == null) {
                                        vars = parseVars(implicit);
                                        for (const p of decidables) vars[p] = 'Prop';
                                        for (const v of Object.values(vars))
                                            if (typeof v === 'string' && /^[^\s()]+$/u.test(v) && v !== 'Prop') typeVars.add(v);
                                    }
                                    // A function-valued binder (`(«\sf{s}» : ℕ → S)`) is data, not a
                                    // hypothesis. After givens have started, it ends the given run so the
                                    // binder moves to `default` with the other variables (trailing case).
                                    // Mid-run data between hypotheses still ends the given run too.
                                    const isData = looksLikeDataArrow(prop, vars, typeVars);
                                    if ((prop.isProp(vars) && !isData) || looksLikeClassHypothesis(colon.lhs, prop)) {
                                        latex.push([propLatex(syntax), latexTag(strStmt(colon.lhs))]);
                                        if (givenStart === null) givenStart = i;
                                    } else if (givenStart !== null) {
                                        givenStop = i;
                                        break;
                                    }
                                } else if (st.arg instanceof L.LeanAssign) {
                                    break;
                                }
                            } else if (st.is_comment()) {
                                // Comments before the first hypothesis stay with `explicit`;
                                // a slot here would shift every given's LaTeX by one.
                                if (givenStart !== null) latex.push(null);
                            } else if (st instanceof L.LeanBrace) {
                                const pivot = i;
                                const par = new L.LeanParenthesis(st.arg, st.indent, st.parent);
                                par.is_closed = true;
                                givenSlice[pivot] = par;
                                break;
                            } else if (st instanceof L.LeanCaret) {
                                // skip
                            } else if (st instanceof L.LeanBracket) {
                                // skip instance arguments in the given section
                            } else if (st instanceof L.LeanArgsSpaceSeparated) {
                                givenSlice.splice(i, 1, ...st.args);
                                --i;
                            } else {
                                error.push({
                                    code: strStmt(st),
                                    line: 0,
                                    info: 'given statement must be of LeanParenthesis Type',
                                    type: 'linter',
                                });
                            }
                        }
                        givenSlice = givenSlice.map((s) => unindentTwo(strStmt(s)));
                        if (givenStart !== null) {
                            if (givenStop != null) {
                                explicit = givenSlice.slice(0, givenStart);
                                default_ = givenSlice.slice(givenStop);
                                if (default_.length)
                                    default_[default_.length - 1] += ' :';
                                givenSlice = givenSlice.slice(givenStart, givenStop);
                            } else {
                                explicit = givenSlice.slice(0, givenStart);
                                givenSlice = givenSlice.slice(givenStart);

                                if (givenSlice.length)
                                    givenSlice[givenSlice.length - 1] += ' :';
                            }
                        } else {
                            explicit = givenSlice;
                            if (explicit.length) explicit[explicit.length - 1] += ' :';
                            givenSlice = [];
                        }

                        if (givenSlice.length) {
                            if (givenSlice.length > latex.length) givenSlice = givenSlice.filter(Boolean);
                            const tagged = latex.map((pair) =>
                                pair
                                    ? `${pair[0]}\\tag*{\$${pair[1]}\$}`
                                    : null,
                            );
                            givenOut = zipped(givenSlice, tagged).map(([g, lx]) => {
                                const o = { lean: g };
                                if (lx) o.latex = lx;
                                else o.insert = true;
                                return o;
                            });
                        }
                    }

                    const proof = innerAssign.rhs;
                    syntax.letBindings = buildLetBindings(imply.length ? imply : flatImplyStmts);
                    let proofOut = null;
                    if (withProof) {
                        let proofNode = proof;
                        if (
                            assignIdx >= 0 &&
                            !(proof instanceof L.LeanBy || proof instanceof L.LeanCalc) &&
                            (proof instanceof L.LeanCaret || !(proof.args && proof.args.length))
                        ) {
                            let end = assignIdx + 1;
                            for (; end < args.length; ++end) {
                                const x = args[end];
                                if (x instanceof L.LeanLineComment && /^(created|updated)\s/i.test(String(x.text || '')))
                                    break;
                            }
                            proofNode = { args: args.slice(assignIdx + 1, end) };
                        }
                        if (by) {
                            proofOut = { [by]: leanModuleMergeProof(proofNode.arg ?? proofNode, echo, syntax) };
                        } else {
                            proofOut = leanModuleMergeProof(proofNode, echo, syntax);
                        }
                    }

                    const implicitStr = unindentTwo(
                        implicit.map((x) => (typeof x === 'string' ? x : strStmt(x))).join('\n'),
                    );

                    lemma.push({
                        comment,
                        ...(commentLines > 1 ? { commentLines } : {}),
                        ...(wrapper ? { wrapper } : {}),
                        accessibility: String(accessibility),
                        attribute,
                        name: strStmt(name).trim(),
                        instImplicit: normalizeInstImplicit(
                            unindentTwo(
                                instImplicit.length ? instImplicit.join('\n') : flatInstImplicit.join('\n'),
                            ),
                        ),
                        implicit: implicitStr,
                        explicit: collectedExplicit ? collectedExplicit.join('\n') : (explicit.length ? explicit.join('\n') : flatExplicit),
                        given: givenOut ?? flatGiven,
                        default: default_.join('\n'),
                        imply: implyOut,
                        proof: proofOut,
                    });
                    comment = null;
                    commentLines = 0;
                } else if (declspec && (typeof declspec.toLatex === 'function' || flatImplyStmts.length > 0)) {
                    const proof0 = innerAssign.rhs;
                    const by = proof0 instanceof L.LeanBy? 'by' : proof0 instanceof L.LeanCalc? 'calc': '';

                    let simpleExplicit = flatExplicit;
                    let simpleName = null;
                    let implyNode = declspec;
                    if (declspec instanceof L.LeanColon && declspec.lhs && !flatExplicit) {
                        const inner = declspec.lhs;

                        if (inner.lhs instanceof L.LeanColon) {
                            const binderNode = inner.lhs.lhs;
                            const collectParens = n => {
                                if (!n) return [];
                                if (n instanceof L.LeanParenthesis) return [n];
                                const a = n.args ?? (n.lhs != null && n.rhs != null ? [n.lhs, n.rhs] : []);
                                return a.flatMap(collectParens);
                            };
                            const parens = collectParens(binderNode);
                            if (parens.length > 0) {
                                const lines = parens.map((p) => {
                                    const arg = p.arg;
                                    if (arg instanceof L.LeanColon && arg.lhs && arg.rhs)
                                        return `(${strStmt(arg.lhs).trim()} : ${normalizeTypeStr(strStmt(arg.rhs))})`;
                                    return strStmt(p);
                                });
                                if (lines.length) {
                                    lines[lines.length - 1] += ' :';
                                    simpleExplicit = lines.join('\n');
                                }
                            }

                            const innerLhs = inner.lhs;
                            implyNode =
                                (innerLhs &&
                                    innerLhs.rhs &&
                                    (innerLhs.rhs instanceof L.LeanStatements || innerLhs.rhs instanceof L.LeanArgsNewLineSeparated))
                                    ? innerLhs.rhs
                                    : inner.rhs || declspec;
                        } else if (declspec.rhs) {
                            // Standard `name (binders) : proposition := by …`
                            // binders live in the colon LHS, proposition in RHS.
                            const nameNode =
                                (inner.lhs instanceof L.LeanToken || inner.lhs instanceof L.LeanProperty)
                                    ? inner.lhs
                                    : (inner instanceof L.LeanToken || inner instanceof L.LeanProperty)
                                        ? inner
                                        : null;
                            if (nameNode) simpleName = nameNode;
                            const collectParens = n => {
                                if (!n) return [];
                                if (n instanceof L.LeanParenthesis) return [n];
                                const a = n.args ?? (n.lhs != null && n.rhs != null ? [n.lhs, n.rhs] : []);
                                return a.flatMap(collectParens);
                            };
                            const parens = collectParens(nameNode === inner ? null : inner);
                            if (parens.length > 0) {
                                const lines = parens.map((p) => {
                                    const arg = p.arg;
                                    if (arg instanceof L.LeanColon && arg.lhs && arg.rhs)
                                        return `(${strStmt(arg.lhs).trim()} : ${normalizeTypeStr(strStmt(arg.rhs))})`;
                                    return strStmt(p);
                                });
                                if (lines.length) {
                                    lines[lines.length - 1] += ' :';
                                    simpleExplicit = lines.join('\n');
                                }
                            }
                            implyNode = declspec.rhs;
                        }
                    }
                    let implyOut;
                    if (flatImplyStmts && flatImplyStmts.length > 0) {
                        const imply = [...flatImplyStmts, assignment.lhs];
                        markRandomVarSequence(imply, flatRvNames);
                        const implyLean = unindentTwo(imply.map((s) => strStmt(s)).join('\n'));
                        const implyShown = implyDisplayStmts(imply);
                        let implyLatex;
                        if (implyShown.length > 1 && implyShown[0] instanceof L.LeanLet) {
                            implyLatex = implyLetAlignLatex(implyShown, syntax);
                        } else {
                            implyLatex = implyShown
                                .map((st) => implyConclusionLatex(st, syntax))
                                .join('\n');
                        }

                        implyOut = { lean: implyLean + ' :=' + (by ? ` ${by}` : ''), latex: withImplyAssignLatex(implyLatex, by) };
                    } else {
                        markRandomVarSequence([implyNode], flatRvNames);
                        const implyLean = unindentTwo(strStmt(implyNode)) + ' :=' + (by ? ` ${by}` : '');
                        const implyLatex = implyConclusionLatex(implyNode, syntax);
                        implyOut = { lean: implyLean, latex: withImplyAssignLatex(implyLatex, by) };
                    }
                    syntax.letBindings = buildLetBindings(flatImplyStmts ?? []);
                    const proof = innerAssign.rhs;
                    let proofOut = null;
                    if (withProof) {
                        const proofArg = proof && typeof proof === 'object' && 'arg' in proof ? proof.arg : proof;
                        const hasProofArgs = proofArg && typeof proofArg === 'object' && Array.isArray(proofArg.args);
                        if (by) {
                            proofOut = { [by]: hasProofArgs ? leanModuleMergeProof(proofArg, echo, syntax) : [] };
                        } else {
                            proofOut = hasProofArgs ? leanModuleMergeProof(proofArg, echo, syntax) : [{ lean: strStmt(proof || ''), latex: null }];
                        }
                    }
                    let attribute = extractAttribute(stmt.attribute);
                    const name = simpleName ?? stmt.assignment;
                    lemma.push({
                        comment,
                        ...(commentLines > 1 ? { commentLines } : {}),
                        ...(wrapper ? { wrapper } : {}),
                        accessibility: String(stmt.accessibility),
                        attribute,
                        name: strStmt(name).trim(),
                        instImplicit: normalizeInstImplicit(unindentTwo(flatInstImplicit.join('\n'))),
                        implicit: '',
                        explicit: simpleExplicit,
                        given: flatGiven,
                        default: '',
                        imply: implyOut,
                        proof: proofOut,
                    });
                    comment = null;
                    commentLines = 0;
                } else {
                    error.push({
                        code: strStmt(declspec),
                        line: 0,
                        info: 'declspec of lemma must be of LeanColon Type',
                        type: 'linter',
                    });
                }
            } else {
                error.push({
                    code: strStmt(stmt),
                    line: 0,
                    info: 'lemma must be of LeanAssign Type',
                    type: 'linter',
                });
            }
        } else if (stmt instanceof L.LeanDef) {
            declaration.push(strStmt(stmt));
        } else if (stmt instanceof L.LeanOpen) {
            if (stmt.local) {
                declaration.push(strStmt(stmt));
                continue;
            }
            let o = stmt.arg;
            if (o instanceof L.LeanArgsSpaceSeparated) {
                if (o.args.length === 2 && o.args[1] instanceof L.LeanParenthesis) {
                    const defs = o.args[1].arg;
                    open.push({
                        [strStmt(o.args[0])]:
                            defs instanceof L.LeanArgsSpaceSeparated
                                ? defs.args.map((a) => strStmt(a))
                                : [strStmt(defs.arg)],
                    });
                } else open.push(o.args.map((a) => strStmt(a)).filter((s) => s.trim()));
            } else open.push([strStmt(o.text)]);
        } else if (stmt instanceof L.LeanAttribute) {
            if (stmt.local) declaration.push(strStmt(stmt));
            else set_option.push(strStmt(stmt));
        } else if (stmt instanceof L.LeanSetOption) {
            const a = stmt.arg;
            if (a instanceof L.LeanArgsSpaceSeparated) set_option.push(a.args.map((x) => strStmt(x)));
        } else if (stmt instanceof L.LeanLineComment) {
            const m = /^(created|updated) on (\d\d\d\d-\d\d-\d\d)$/.exec(stmt.text);
            if (m) date[m[1]] = m[2];
            else {
                comment = stmt.text;
                commentLines = 1;
            }
        } else if (stmt instanceof L.LeanBlockComment) {
            comment = stmt.text;
            commentLines = stmt.height;
        }
    }

    return {
        imports: $import,
        open,
        set_option,
        declaration,
        lemma,
        date,
        error,
    };
}
export class LeanModule extends LeanStatements {
    attachLocalOpens() {
        // Parse commands in their normal module context, then bind local opens
        // from right to left so an inner local open is one command.
        for (let i = this.args.length - 2; i >= 0; i--) {
            const open = this.args[i];
            if (!((open instanceof L.LeanOpen || open instanceof L.LeanAttribute) && open.local)) continue;
            let end = i + 1;
            while (end < this.args.length &&
                (this.args[end] instanceof L.LeanCaret ||
                 this.args[end] instanceof L.LeanLineComment ||
                 this.args[end] instanceof L.LeanBlockComment)) end++;
            if (end === this.args.length) continue;
            for (const node of this.args.splice(i + 1, end - i)) {
                if (!(node instanceof L.LeanCaret)) open.push(node);
            }
        }
    }
    static { this.register(); }

    /**
     * Optional hook set by `server/parser/lean.js` (`compile`) so
     * `new LeanModule(sourceText)` works like `compile(sourceText)`.
     * @type {((code: string) => LeanModule) | null}
     */
    static compileSource = null;

    /**
     * @param {Lean[] | string} argsOrSource args array, or full Lean source text
     * @param {number} [indent]
     * @param {number} [level]
     * @param {import('../node.js').Node | null} [parent]
     */
    constructor(argsOrSource, indent = 0, level = 0, parent = null) {
        if (typeof argsOrSource === 'string') {
            const compileSource = LeanModule.compileSource;
            if (typeof compileSource !== 'function') {
                throw new TypeError(
                    'LeanModule(source) needs server/parser/lean.js loaded (compileSource hook)',
                );
            }
            const built = compileSource(argsOrSource);
            super(built.args, 0, 0, null);
            for (const a of this.args) if (a) a.parent = this;
            return;
        }
        super(argsOrSource, indent, level, parent);
    }

    get root() {
        return this;
    }

    /**
     * Lean 4.9 `module` file (header is the first statement). Its declarations are
     * module-private unless marked `public`, and all imports are `public import`.
     * The echo writes a plain file and drops the header, so it marks `kwargs.moduleFile`.
     */
    get is_module_file() {
        if (this.kwargs.moduleFile === true) return true;
        const [first] = this.args;
        return first instanceof L.LeanToken && first.text === 'module';
    }

    get stack_priority() {
        return -3;
    }

    array_push(vars, lhs, rhs) {
        arrayPushVars(vars, lhs, rhs);
    }

    create_property(module, line) {
        const parts = String(module).split('.');
        return parts.reduce((carry, token) => {
            const t = new L.LeanToken(token, 0, 0);
            t.line = line;
            if (!carry) return t;
            const property = new L.LeanProperty(carry, t, 0, 0);
            property.line = line;
            return property;
        }, null);
    }

    decode(json, latex, structs) {
        const keys = Object.keys(json).filter((key) => key !== 'struct');
        if (!keys.length) return;
        const line = keys[0];
        const push = (bag, value) => {
            if (value === undefined) return;
            if (Object.prototype.hasOwnProperty.call(bag, line)) {
                if (!Array.isArray(bag[line])) bag[line] = [bag[line]];
                bag[line].push(value);
            } else {
                bag[line] = value;
            }
        };
        push(latex, json[line]);
        if (structs) push(structs, json.struct);
    }

    echo() {
        this.import('Syntax.Tactic.Echo');
        const {args} = this;
        for (const arg of args) {
            // Source diagnostics use the keyword line. The Echo declaration renders
            // the attribute as part of the declaration, starting one or more lines earlier.
            if (arg instanceof L.LeanDef && arg.attribute?.line != null) {
                arg.line = arg.attribute.line;
            }
            arg.echo();
        }
    }

    echo2vue(_leanFile) {
        throw new Error(
            'LeanModule.echo2vue runs only on the Node server (see server/lean/echo2vue.js `runEcho2Vue`).',
        );
    }

    /**
     * After writing `*.echo.lean` with inflated maxHeartbeats (×5 for Lean server),
     * revert those nodes in the AST so `render2vue` reports the original values.
     */
    restoreMaxHeartbeats() {
        for (const node of this.args) {
            if (node instanceof L.LeanSetOption) {
                const arg = node.arg;
                if (arg instanceof L.LeanArgsSpaceSeparated && arg.args.length === 2) {
                    const [nameTok, valTok] = arg.args;
                    if (
                        nameTok instanceof L.LeanToken &&
                        valTok instanceof L.LeanToken &&
                        nameTok.text === 'maxHeartbeats'
                    ) {
                        const v = parseInt(String(valTok.text), 10);
                        if (!Number.isNaN(v)) {
                            valTok.text = String(Math.floor(v / 5));
                            break;
                        }
                    }
                }
            }
        }
    }

    import(module) {
        const first = this.args[0];
        const publicImport = first instanceof L.LeanToken && first.text === 'module';
        let index = 0;
        if (publicImport) {
            // Keep the module header and its optional blank line before the public import.
            index = this.args[1] instanceof L.LeanCaret ? 2 : 1;
        }
        const at = publicImport ? (this.args[index]?.line ?? index + 1) : 1;
        Lean.shiftLines(this, at, 1);
        this.line = 1;
        const node = new L.LeanImport(this.create_property(module, at), 0, 0);
        node.line = at;
        node.parent = this;
        if (publicImport) node.kwargs.accessibility = 'public';
        this.args.splice(index, 0, node);
    }

    /**
     * Port of `LeanModule::insert`.
     * @param {LeanCaret} caret
     * @param {string | typeof Lean} func class name or constructor
     */
    insert(caret, func, type) {
        const last = this.args[this.args.length - 1];
        if (last === caret && caret instanceof L.LeanCaret) {
            const Ctor = typeof func === 'string' ? L[func] : func;
            this.push(new Ctor(caret, this.indent, caret.level));
            return caret;
        }
        return caret;
    }

    parse_vars(implicit) {
        return parseVars(implicit);
    }

    parse_vars_default(defaultList) {
        const vars = [];
        for (const parenthesis of defaultList) {
            if (parenthesis instanceof L.LeanParenthesis) {
                const colon = parenthesis.arg;
                if (colon instanceof L.LeanColon) arrayPushVars(vars, colon.lhs, colon.rhs);
            }
        }
        return vars;
    }

    render2vue(echo, modify = null, syntax = {}, opts = {}) {
        return leanModuleRender2vue(this, echo, modify, syntax, opts);
    }

    static merge_proof(proof, echo, syntax = {}) {
        return leanModuleMergeProof(proof, echo, syntax);
    }

    leanModuleStrSegments() {
        const args = this.args;
        /** @type {string[]} */
        const parts = [];
        const skip = new Set();
        const indentText = (s, indent) => {
            if (indent <= 0) return s;
            const pad = ' '.repeat(indent);
            return s
                .split('\n')
                .map((line) => (line === '' ? line : pad + line))
                .join('\n');
        };
        // Blank lines travel as `leadingBlanks` on the next statement. The
        // module joins segments with a single newline, so the gap has to be
        // prefixed here or a relocated `-- created` loses those lines.
        const withGap = (node, text) => {
            const gap = node?.leadingBlanks || 0;
            return gap ? '\n'.repeat(gap) + text : text;
        };
        for (let i = 0; i < args.length; i++) {
            if (skip.has(i)) continue;
            const a = args[i];
            if (a == null) continue;
            // Match LeanStatements: a trailing comment shares the preceding
            // command's last source line, even after Echo inserts tactics.
            if (a instanceof L.LeanLineComment && !a.leadingBlanks && parts.length &&
                args[i - 1] && !(args[i - 1] instanceof L.LeanCaret) &&
                Lean.lastSourceLine(args[i - 1]) === a.line) {
                parts[parts.length - 1] += ' ' + String(a);
                continue;
            }
            if (a instanceof L.LeanCaret) {
                parts.push(withGap(a, String(a)));
                continue;
            }
            if (a instanceof L.LeanDef) {
                const asn = a.assignment;
                if (asn instanceof L.LeanAssign && asn.rhs instanceof L.LeanCaret) {
                    const tail = consumeEchoAssignProofTail(args, i + 1, indentText);
                    if (tail) {
                        for (let k = i + 1; k <= tail.endJ; k++) skip.add(k);
                        const acc = a.accessibility === 'public' ? '' : `${a.accessibility} `;
                        const kw = `${acc}${a.func} `;
                        const head = a.attribute ? `${String(a.attribute)}\n${kw}` : kw;
                        const asnPad = ' '.repeat(Math.max(0, asn.indent ?? 0));
                        let block = `${head}${asnPad}${String(asn.lhs)} :=`;
                        for (const c of tail.cmts) block += `\n${String(c)}`;
                        block += `\n${tail.proofStr}`;
                        parts.push(withGap(a, block));
                        continue;
                    }
                }
            }
            if (a instanceof L.LeanAssign && a.rhs instanceof L.LeanCaret) {
                const tail = consumeEchoAssignProofTail(args, i + 1, indentText);
                if (tail) {
                    for (let k = i + 1; k <= tail.endJ; k++) skip.add(k);
                    const asnPad = ' '.repeat(Math.max(0, a.indent ?? 0));
                    let block = `${asnPad}${String(a.lhs)} :=`;
                    for (const c of tail.cmts) block += `\n${String(c)}`;
                    block += `\n${tail.proofStr}`;
                    parts.push(withGap(a, block));
                    continue;
                }
            }
            if (a instanceof L.LeanTactic) {
                const next = i + 1 < args.length ? args[i + 1] : null;
                let danglingStc = false;
                for (let k = 0; k < a.args.length; k++) {
                    const x = a.args[k];
                    if (x instanceof L.LeanSequentialTacticCombinator && x.arg instanceof L.LeanCaret) {
                        danglingStc = true;
                        break;
                    }
                }
                if (danglingStc && next instanceof L.LeanTacticBlock) {
                    skip.add(i + 1);
                    const indent = Math.max(a.indent ?? 0, next.indent ?? 0);
                    const as = String(a);
                    const ns = String(next);
                    const join = as.endsWith('\n') ? '' : '\n';
                    parts.push(withGap(a, indentText(`${as}${join}${ns}`, indent)));
                    continue;
                }
            }
            if (a instanceof L.LeanColon && a.parent === this) {
                const indent = a.indent ?? 0;
                if (indent > 0) {
                    let k = i + 1;
                    while (k < args.length && args[k] instanceof L.LeanCaret) k++;
                    let next = args[k];
                    const echoTail =
                        next instanceof L.LeanAssign &&
                        next.rhs instanceof L.LeanCaret &&
                        consumeEchoAssignProofTail(args, k + 1, indentText);
                    let assignAfterColon = next;
                    if (!(next instanceof L.LeanAssign)) {
                        let j = k;
                        while (j < args.length) {
                            const x = args[j];
                            if (x instanceof L.LeanCaret) {
                                j++;
                                continue;
                            }
                            if (x instanceof L.Lean_land) {
                                j++;
                                continue;
                            }
                            if (x instanceof L.LeanAssign) {
                                assignAfterColon = x;
                                break;
                            }
                            break;
                        }
                    }
                    let prevIdx = i - 1;
                    while (prevIdx >= 0) {
                        const p = args[prevIdx];
                        if (p == null || p instanceof L.LeanCaret) {
                            prevIdx--;
                            continue;
                        }
                        if (
                            p instanceof L.LeanBrace ||
                            p instanceof L.LeanBracket ||
                            p instanceof L.LeanParenthesis ||
                            p instanceof L.LeanLineComment ||
                            p instanceof L.LeanBlockComment
                        ) {
                            prevIdx--;
                            continue;
                        }
                        break;
                    }
                    const lemmaColonMatchBy =
                        prevIdx >= 0 &&
                        args[prevIdx] instanceof L.LeanLemma &&
                        assignAfterColon instanceof L.LeanAssign &&
                        assignAfterColon.rhs instanceof L.LeanBy &&
                        (assignAfterColon.lhs instanceof L.LeanMatch ||
                            assignAfterColon.lhs instanceof L.LeanParenthesis);
                    if (echoTail || lemmaColonMatchBy) {
                        const lines = String(a).split('\n');
                        if (lines[0] !== '') lines[0] = ' '.repeat(indent) + lines[0];
                        parts.push(withGap(a, lines.join('\n')));
                        continue;
                    }
                }
            }
            let out = String(a);
            if (a instanceof L.LeanTactic && (a.indent ?? 0) === 0) {
                let p = i - 1;
                while (p >= 0 && (args[p] instanceof L.LeanCaret || args[p] == null || skip.has(p))) p--;
                const prev = p >= 0 ? args[p] : null;
                const indent = prev instanceof L.LeanLet ? prev.indent ?? 0 : 0;
                if (indent > 0) out = ' '.repeat(indent) + out;
            }
            parts.push(withGap(a, out));
        }
        return parts;
    }

    strFormat() {
        this._moduleStrSegs = this.leanModuleStrSegments();
        const n = this._moduleStrSegs.length;
        if (n === 0) return '';
        return Array(n).fill('%s').join('\n');
    }

    strArgs() {
        const segs = this._moduleStrSegs ?? this.leanModuleStrSegments();
        delete this._moduleStrSegs;
        return segs;
    }

    insert_word(caret, word) {
        return caret.push_token(word);
    }

    // insert_colon, insert_if, insert_left, insert_newline, insert_space, insert_tactic: inherit `LeanStatements` / `Lean`.
}
