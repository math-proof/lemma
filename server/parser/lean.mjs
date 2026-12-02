import '../../client/js/py.js';
import { AbstractParser } from './node.mjs';
import { isIdentContinueToken } from './lean/utility.mjs';

// Each family module registers its classes in `Lean.classes` (`static { this.register(); }`)
// when it is evaluated, so every module is imported here even when nothing is re-exported.
import { Lean } from './lean/base.mjs';
import './lean/abstract.mjs';
import './lean/atomic.mjs';
import './lean/range.mjs';
import './lean/property.mjs';
import './lean/colon.mjs';
import './lean/assign.mjs';
import './lean/boolean.mjs';
import './lean/relational.mjs';
import './lean/membership.mjs';
import './lean/lazy.mjs';
import './lean/pipeline.mjs';
import './lean/indexing.mjs';
import './lean/isinstance.mjs';
import './lean/logic.mjs';
import './lean/set.mjs';
import './lean/statements.mjs';
import './lean/module.mjs';
import './lean/command.mjs';
import './lean/bar.mjs';
import './lean/arrows.mjs';
import './lean/negation.mjs';
import './lean/match.mjs';
import './lean/ite.mjs';
import './lean/args.mjs';
import './lean/tactic.mjs';
import './lean/decl.mjs';
import './lean/fun.mjs';
import './lean/bigops.mjs';
import './lean/quantifier.mjs';
import './lean/paired.mjs';
import './lean/arithmetic.mjs';

const L = Lean.classes;

export {
    token2classname,
    leanInfixContinue,
    LeanProp,
    LeanGetElemBase,
    LeanGetElemBaseBinary,
} from './lean/utility.mjs';
export { Lean } from './lean/base.mjs';
export { LeanArgs, LeanUnary, LeanBinary } from './lean/abstract.mjs';
export { LeanCaret, LeanToken, LeanLineComment } from './lean/atomic.mjs';
/**
 * Extra binary operators from `token2classname`. Defined in `./lean/atomic.mjs`.
 * Re-exported here so `constructor.name` and declaration order stay put.
 */
export {
    Lean_ominus,
    Lean_oslash,
    Lean_circledcirc,
    Lean_circledast,
    Lean_circleeq,
    Lean_circleddash,
    Lean_boxplus,
    Lean_boxminus,
    Lean_boxtimes,
    Lean_dotsquare,
    LeanEDiv,
} from './lean/atomic.mjs';
export { LeanUpto } from './lean/range.mjs';
export { LeanProperty } from './lean/property.mjs';
export { LeanColon } from './lean/colon.mjs';
export { LeanAssign } from './lean/assign.mjs';
export { LeanBinaryBoolean } from './lean/boolean.mjs';
export {
    LeanRelational,
    Lean_gt,
    Lean_ge,
    Lean_lt,
    Lean_le,
    LeanEq,
    Lean_perp,
    LeanDistributed,
    LeanBEq,
    Lean_bne,
    Lean_ne,
    Lean_equiv,
    LeanNotEquiv,
    Lean_simeq,
    Lean_approx,
    Lean_asymp,
    LeanDvd,
    Lean_ll,
    Lean_gg,
} from './lean/relational.mjs';
export { Lean_in, Lean_notin, Lean_leftrightarrow } from './lean/membership.mjs';
export { Lean_lazy } from './lean/lazy.mjs';
export { LeanMethodChaining } from './lean/pipeline.mjs';
export {
    LeanGet,
    LeanGetWhiteSquareBracket,
    LeanGetElemQue,
    LeanGetElemQuote,
} from './lean/indexing.mjs';
export { Lean_is, Lean_is_not } from './lean/isinstance.mjs';
export {
    LeanLogic,
    LeanLogicAnd,
    LeanLogicOr,
    LeanLogicXor,
    Lean_lor,
    Lean_land,
} from './lean/logic.mjs';
export {
    LeanSetOperator,
    Lean_setminus,
    Lean_cup,
    Lean_cap,
    Lean_subseteq,
    Lean_subset,
    Lean_supseteq,
    Lean_supset,
} from './lean/set.mjs';
export { LeanStatements } from './lean/statements.mjs';
export { LeanModule } from './lean/module.mjs';
export { LeanRightarrow, Lean_rightarrow, Lean_mapsto } from './lean/arrows.mjs';
export { LeanIte } from './lean/ite.mjs';
export {
    LeanArgsSpaceSeparated,
    LeanArgsNewLineSeparated,
    LeanArgsIndented,
    LeanArgsCommaSeparated,
    LeanArgsSemicolonSeparated,
    LeanArgsCommaNewLineSeparated,
} from './lean/args.mjs';
export {
    LeanSyntax,
    LeanDeclarationEquations,
    LeanWith,
    LeanTactic,
    LeanBy,
    LeanAt,
    LeanSequentialTacticCombinator,
} from './lean/tactic.mjs';
export {
    Lean_def,
    Lean_theorem,
    Lean_abbrev,
    Lean_class,
    Lean_instance,
    Lean_macro,
    Lean_syntax,
    Lean_lemma,
} from './lean/decl.mjs';
export { LeanDoubleQuotes, LeanParenthesis } from './lean/paired.mjs';
export {
    LeanArithmetic,
    LeanAdd,
    LeanSub,
    LeanMul,
    Lean_times,
    LeanMatMul,
    Lean_bullet,
    Lean_odot,
    Lean_otimes,
    Lean_oplus,
    LeanDiv,
    LeanFDiv,
    LeanBitAnd,
    LeanBitwiseAnd,
    LeanBitwiseXor,
    LeanCond,
    LeanBitwiseOr,
    LeanPow,
    Lean_lll,
    Lean_ggg,
    LeanModular,
    LeanConstruct,
    LeanAppend,
    Lean_sqcup,
    Lean_sqcap,
    Lean_cdotp,
    Lean_circ,
    Lean_blacktriangleright,
    LeanUnaryArithmeticPost,
} from './lean/arithmetic.mjs';

function tokenize(text) {
    return text.match(/[A-Za-z_](?:[\w'?]|!(?!=))*|\w+|\W/gu) ?? [];
}

export class LeanParser extends AbstractParser {
    constructor() {
        super(null);
        this.tokens = [];
        this.tokenLine = null;
        this._start_idx = 0;
        this.root = null;
    }

    get start_idx() {
        return this._start_idx;
    }

    /** Move the cursor and publish its 1-based source line to newly built nodes. */
    set start_idx(i) {
        this._start_idx = i;
        Lean.currentLine = this.tokenLine?.[i] ?? null;
    }

    toString() {
        return String(this.root);
    }

    /**
     * Port of `LeanParser::build`.
     * @param {string} text
     */
    build(text) {
        this.init();
        const appendedNewline = !text.endsWith('\n');
        if (appendedNewline) text += '\n';
        this.tokens = tokenize(text);
        const { tokens } = this;
        const length = tokens.length;
        this.tokenLine = new Int32Array(length);
        let line = 1;
        for (let i = 0; i < length; i++) {
            this.tokenLine[i] = line;
            if (tokens[i] === '\n') line++;
        }
        try {
            this.start_idx = 0;
            for (; this.start_idx < length; ++this.start_idx) {
                this.parse(tokens[this.start_idx], this);
                if (!this.caret) break;
            }
            if (this.start_idx >= length && this.caret instanceof L.LeanCaret) {
                // A source that does not end in a newline still gets one so the
                // last statement flushes. That caret is printed on its own line,
                // the line after the last source line.
                this.caret.line = line;
            }
            this.root.attachLocalOpens();
            return this.root;
        } finally {
            Lean.currentLine = null;
        }
    }

    init() {
        const caret = new L.LeanCaret(0, 0);
        caret.line = 1;
        this.caret = caret;
        this.root = new L.LeanModule([caret], 0, 0);
        this.root.line = 1;
    }

    parseKeywordAsPropertyField(caret, token) {
        if (caret instanceof L.LeanCaret && caret.parent instanceof L.LeanProperty) {
            let word = token;
            while (isIdentContinueToken(this.tokens[this.start_idx + 1])) {
                this.start_idx++;
                word += this.tokens[this.start_idx];
            }
            return caret.parent.insert_word(caret, word);
        }
    }
}

export function compile(code) {
    return LeanParser.instance.build(code);
}

LeanParser.instance = new LeanParser();
/** Allow `new LeanModule(src)` (see LeanModule.constructor). */
L.LeanModule.compileSource = compile;
/**
 * Parse a Lean source file and extract the theorem structure.
 *
 * Designed for FLT solution files (`S_<key>.lean`) which carry a theorem named
 * `solution` (the convention); some files also define helper theorems first.
 *
 * Returns a JSON object:
 *   { imports, namespace, theoremName, binders, conclusion, proof, key }
 *
 * @param {string} source - Lean source text
 * @param {string} [key] - the FLT key (from `S_<key>.lean`); used verbatim when
 *   supplied, otherwise derived from a `P2MW.S_<key>` / `P2M.S_<key>` namespace.
 * @returns {{imports:string[],namespace:string,theoremName:string,binders:string,conclusion:string,proof:string,key:string}|null}
 */
export function parseTheoremFile(source, key) {
    const ast = compile(source);
    if (!(ast instanceof L.LeanModule)) return null;

    const imports = [];
    let namespace = '';
    for (const node of ast.args) {
        if (!node) continue;
        if (node instanceof L.Lean_import) {
            imports.push(String(node).replace(/^import\s+/, '').trim());
        } else if (node instanceof L.Lean_namespace) {
            namespace = String(node).replace(/^namespace\s+/, '').trim();
        }
    }

    if (key == null) {
        if (namespace.startsWith('P2MW.S_')) {
            key = namespace.slice('P2MW.S_'.length);
        } else if (namespace.startsWith('P2M.S_')) {
            key = namespace.slice('P2M.S_'.length);
        } else {
            key = null;
        }
    }

    // Prefer `theorem/lemma solution`, then `theorem/lemma main`, otherwise the
    // first theorem/lemma in the file.
    let declMatch = /\b(?:theorem|lemma)\s+solution\b/.exec(source);
    if (!declMatch) declMatch = /\b(?:theorem|lemma)\s+main\b/.exec(source);
    if (!declMatch) declMatch = /\b(?:theorem|lemma)\s+(\S+)/.exec(source);
    if (!declMatch) return null;
    const theoremName = declMatch[0].trim().split(/\s+/)[1];
    const declStart = declMatch.index;

    // The declaration's terminating ':=' is the first ':=' after the keyword.
    const restart = source.slice(declStart);
    const assignMatch = /:=/.exec(restart);
    if (!assignMatch) return null;
    const assignIdx = declStart + assignMatch.index;

    // Declaration text: from the theorem keyword up to (but not including) ':='.
    let fullDecl = source.slice(declStart, assignIdx);
    fullDecl = fullDecl.replace(/^(?:theorem|lemma)\s+\S+\s*/, '').trim();

    // Split binders from conclusion at the first ':' at bracket depth 0.
    let depth = 0;
    let colonIdx = -1;
    for (let i = 0; i < fullDecl.length; i++) {
        const ch = fullDecl[i];
        if (ch === '{' || ch === '[' || ch === '(') depth++;
        else if (ch === '}' || ch === ']' || ch === ')') depth--;
        else if (ch === ':' && depth === 0) {
            colonIdx = i;
            break;
        }
    }
    if (colonIdx < 0) return null;
    const binders = fullDecl.slice(0, colonIdx).trim();
    const conclusion = fullDecl.slice(colonIdx + 1).trim();

    // Proof: raw source after ':='.  Drop a leading 'by' keyword so the rest is
    // the tactic block; otherwise keep the proof term verbatim.
    let proofStyle = 'term';
    let proof = source.slice(assignIdx + 2);
    const byTail = proof.match(/^[\s\n]*\bby\b/);
    if (byTail) {
        proofStyle = 'by';
        proof = proof.slice(byTail[0].length);
    }
    proof = proof.replace(/^\s*\n/, '');
    proof = proof.replace(/\n\s*(end\b[^\n]*)?\s*$/, '\n');

    return { imports, namespace, theoremName, binders, conclusion, proof, proofStyle, key };
}
