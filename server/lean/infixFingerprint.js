/**
 * Readable form of a fingerprint tree. The stored JSON is unchanged.
 * `T(x)` is the postfix transpose `xᵀ`, and `Inv(x)` is `x⁻¹`.
 */

import { isBinderDomain } from '../parser/lean/json2regex.js';
import { constantHeads } from '../parser/lean/utility.js';

/** Nullary JSON heads shown with their familiar mathematical spelling. */
const CONSTANT_DISPLAY = new Map(
  [...constantHeads].map(([source, head]) => [head, source]),
);

/** Tighter operators bind first. `assoc` decides which side keeps its parentheses. */
const INFIX = {
  Pow: { op: '^', prec: 85, assoc: 'right' },
  SMul: { op: '•', prec: 83, assoc: 'left' },
  // `infixl:100`, tighter than application, so `Exp f₁ ⊙ f₂` is `(Exp f₁) ⊙ f₂`.
  Odot: { op: '⊙', prec: 92, assoc: 'left' },
  Dot: { op: '⬝', prec: 82, assoc: 'left' },
  DotProduct: { op: '⬝ᵥ', prec: 72, assoc: 'left' },
  Mul: { op: '*', prec: 80, assoc: 'left' },
  Div: { op: '/', prec: 80, assoc: 'left' },
  Mod: { op: '%', prec: 75, assoc: 'left' },
  SDiff: { op: '\\', prec: 80, assoc: 'left' },
  Add: { op: '+', prec: 70, assoc: 'left' },
  Sub: { op: '-', prec: 70, assoc: 'left' },
  Min: { op: '⊓', prec: 70, assoc: 'left' },
  Max: { op: '⊔', prec: 70, assoc: 'left' },
  Union: { op: '∪', prec: 70, assoc: 'left' },
  Append: { op: '++', prec: 65, assoc: 'right' },
  Cons: { op: '::', prec: 65, assoc: 'right' },
  Construct: { op: '::', prec: 65, assoc: 'right' },
  Eq: { op: '=', prec: 50, assoc: 'none' },
  // Almost-everywhere equality `=ᵐ`. The measure `[π]` is not in the JSON children.
  MEq: { op: '=ᵐ', prec: 50, assoc: 'none' },
  XEq: { op: '≈', prec: 50, assoc: 'none' },
  Ne: { op: '≠', prec: 50, assoc: 'none' },
  Simeq: { op: '≃', prec: 50, assoc: 'none' },
  Indep: { op: '⟂ᵢ', prec: 50, assoc: 'none' },
  MulVec: { op: '*ᵥ', prec: 73, assoc: 'none' },
  VecMul: { op: 'ᵥ*', prec: 73, assoc: 'none' },
  Lt: { op: '<', prec: 50, assoc: 'none' },
  Gt: { op: '>', prec: 50, assoc: 'none' },
  Le: { op: '≤', prec: 50, assoc: 'none' },
  Ge: { op: '≥', prec: 50, assoc: 'none' },
  HEq: { op: '≍', prec: 50, assoc: 'none' },
  HEqual: { op: '＝', prec: 50, assoc: 'none' },
  In: { op: '∈', prec: 50, assoc: 'none' },
  Subset: { op: '⊆', prec: 50, assoc: 'none' },
  Supset: { op: '⊇', prec: 50, assoc: 'none' },
  Colon: { op: ':', prec: 40, assoc: 'none' },
  // Named argument `(m := d)`. Looser than application, so it is parenthesized as an argument.
  Assign: { op: ':=', prec: 15, assoc: 'none' },
  And: { op: '∧', prec: 35, assoc: 'right' },
  Prod: { op: '×', prec: 35, assoc: 'right' },
  Cond: { op: '|', prec: 32, assoc: 'left' },
  Or: { op: '∨', prec: 30, assoc: 'right' },
  Iff: { op: '↔', prec: 20, assoc: 'none' },
  // Lean `infixr:25`. A right-nested codomain stays bare; a function domain does not.
  Function: { op: '→', prec: 25, assoc: 'right' },
};

const PREFIX = {
  Sqrt: { op: '√', prec: 88 },
  Neg: { op: '-', prec: 75 },
  Not: { op: '¬', prec: 60 },
};

/** Quantifier or big operator: `∀ binder, body`, `∑ binder, body`. */
const BINDER = {
  All: '∀',
  // `∃` is stored under the path token `Any` (`Lean_exists.pathToken`).
  Any: '∃',
  Sum: '∑',
  Prod: '∏',
  Integral: '∫',
};

/**
 * Numeric binders stop before `=` (`∑ i, f i = 0` parses as `(∑ i, f i) = 0`,
 * verified with Lean), so they need no parentheses next to a comparison. The
 * logical binders keep precedence 10: `∃ x, P x ∧ Q` swallows the `∧`.
 */
const NUMERIC_BINDER_PREC = 60;
const NUMERIC_BINDERS = new Set(['Sum', 'Prod', 'Integral']);

/** `‖x‖`, `|x|`, `⌈x⌉`, `{a, b}`, and a joint `(a, b)`. The delimiters group the inside. */
const DELIM = {
  Norm: ['‖', '‖'],
  Abs: ['|', '|'],
  Ceil: ['⌈', '⌉'],
  Floor: ['⌊', '⌋'],
  Card: ['|', '|'],
  Brace: ['{', '}'],
  Joint: ['(', ')'],
};

/** `Icc a b` is `[a, b]`, `Ico` is `[a, b)`, `Ioc` is `(a, b]`, `Ioo` is `(a, b)`. */
const INTERVAL = {
  Icc: ['[', ']'],
  Ico: ['[', ')'],
  Ioc: ['(', ']'],
  Ioo: ['(', ')'],
};

/** `∇[x] body`, `∂[x] body`, `ℙ[π] event`, `𝔼[x] body`. */
const INDEXED = {
  Grad: '∇',
  Deriv: '∂',
  Prob: 'ℙ',
  Expect: '𝔼',
};

const CALL = 90;
const ATOM = 100;
const POST = 95;

const SUBSCRIPT = '₀₁₂₃₄₅₆₇₈₉';

/**
 * Display form of a stored variable leaf: `$n` (free, numbered by first
 * appearance) → `fₙ`, `?n` (De Bruijn bound) → `bₙ`. Anonymous leaves (`_`)
 * and numerals are unchanged.
 */
function leafText(text) {
  if (text === 'One') return '𝟙';
  if (text === 'Infty') return '∞';
  const match = /^([$?])(\d+)$/.exec(text);
  if (!match) return text;
  const digits = [...match[2]].map((digit) => SUBSCRIPT[Number(digit)]).join('');
  return (match[1] === '?' ? 'b' : 'f') + digits;
}

function side(child, prec, which, assoc) {
  if (child.prec > prec) return child.text;
  if (child.prec < prec) return `(${child.text})`;
  if (assoc === 'left' && which === 'left') return child.text;
  if (assoc === 'right' && which === 'right') return child.text;
  return `(${child.text})`;
}

function chain(spec, children) {
  let acc = children[0];
  for (let i = 1; i < children.length; i++) {
    const left = side(acc, spec.prec, 'left', spec.assoc);
    const right = side(children[i], spec.prec, 'right', spec.assoc);
    acc = { text: `${left} ${spec.op} ${right}`, prec: spec.prec };
  }
  return acc;
}

function stackText(rawChildren) {
  const domain = rawChildren[0];
  const body = rawChildren.slice(1).map((part) => infix(part)).filter((part) => part.text)
    .map((part) => part.text)
    .join(', ');
  const andBounds =
    domain && typeof domain === 'object' && !Array.isArray(domain) && Object.keys(domain)[0] === 'And'
      ? (Array.isArray(domain.And) ? domain.And : [domain.And])
      : null;
  let head;
  if (andBounds && andBounds.length > 1) {
    // And is innermost-first; Lean source order is outer-to-inner.
    head = [...andBounds].reverse()
      .map((part) => infix(part).text)
      .filter(Boolean)
      .map((text) => `[${text}]`)
      .join('');
  } else {
    const bounds = andBounds
      ?? (Array.isArray(domain) ? domain : [domain]);
    const items = bounds.map((part) => infix(part).text).filter(Boolean).join(', ');
    head = `[${items}]`;
  }
  return { text: body ? `${head} ${body}` : head, prec: 10 };
}

function postfix(arg, op, prec = POST) {
  // An application argument gets parentheses (`(RotaryOn f g)ᵀ`).
  const text = arg.prec <= CALL ? `(${arg.text})` : arg.text;
  return { text: text + op, prec };
}

function delimited(open, close, children) {
  return { text: `${open}${children.map((part) => part.text).join(', ')}${close}`, prec: ATOM };
}

/**
 * Lean application is left-associative juxtaposition: `f a b` means `(f a) b`,
 * but an application argument needs parentheses: `f a (g b)`.
 * A head keeps its parentheses only when it is looser than application
 * (`(a + b) c`). A bare constant is an atom, so `f g` stays unparenthesized.
 */
function parenthesize(part, asHead) {
  if (!part?.text) return '';
  const wrap = asHead ? part.prec < CALL : part.prec <= CALL;
  return wrap ? `(${part.text})` : part.text;
}

function indexed(op, children) {
  if (!children.length) return { text: op, prec: 10 };
  const [head, ...rest] = children;
  const body = rest.map((part) => parenthesize(part, false)).join(', ');
  return { text: body ? `${op}[${head.text}] ${body}` : `${op}[${head.text}]`, prec: 10 };
}

/** One tree, or one line per tree when a step stored several. Renders free
 * leaves `$n` as `fₙ` and bound leaves `?n` as `bₙ`, with Lean-like
 * application juxtaposition. A nested application argument is parenthesized
 * (`f a (g b)`); a bare constant argument is not (`f g`).
 */
export function infixFingerprint(json) {
  if (Array.isArray(json) && !(typeof json[0] === 'string' && /^[$?]\d+$/.test(json[0])))
    return json.map((tree) => infix(tree).text).filter(Boolean).join('\n');
  return infix(json).text;
}

function infix(json) {
  if (json == null || json === '') return { text: '', prec: ATOM };
  if (typeof json === 'string') return { text: leafText(json), prec: ATOM };
  if (Array.isArray(json)) {
    // A plain array is one expression applied to arguments
    // (e.g. `(Matrix.rotaryOn u v θ).transpose i j`). First element is the
    // head expression, rest are arguments — all space-separated.
    const parts = json.map((part) => infix(part)).filter((part) => part.text);
    if (parts.length > 1) {
      return {
        text: parts.map((part, i) => parenthesize(part, i === 0)).join(' '),
        prec: CALL,
      };
    }
    if (parts.length === 1) return parts[0];
    return { text: '', prec: 0 };
  }
  const head = Object.keys(json)[0];
  const rawChildren = Array.isArray(json[head]) ? json[head] : [json[head]];
  // Nullary heads keep their source spelling in the readable fingerprint.
  if (head === 'One' && rawChildren.length === 0) return { text: '𝟙', prec: ATOM };
  if (head === 'Infty' && rawChildren.length === 0) return { text: '∞', prec: ATOM };
  if (rawChildren.length === 0 && CONSTANT_DISPLAY.has(head))
    return { text: CONSTANT_DISPLAY.get(head), prec: ATOM };
  if (head === 'Stack') return stackText(rawChildren);
  const children = rawChildren.map((part) => infix(part)).filter((part) => part.text);
  if (head === 'Semicolon') {
    return { text: children.map((part) => part.text).join('; '), prec: ATOM };
  }
  const delim = DELIM[head];
  if (delim) return delimited(delim[0], delim[1], children);
  const span = INTERVAL[head];
  if (span && children.length === 2) {
    return { text: `${span[0]}${children[0].text}, ${children[1].text}${span[1]}`, prec: ATOM };
  }
  const indexedOp = INDEXED[head];
  if (indexedOp && (head !== 'Prob' || rawChildren.length === 2)) return indexed(indexedOp, children);
  const binderProduct = head === 'Prod' && isBinderDomain(rawChildren[0]);
  if (head === 'Imp' && rawChildren.length === 2 && children.length === 2) {
    const [lhs, rhs] = children;
    const { op, prec } = INFIX.Function;
    // Group propositions explicitly, leaving a right-nested arrow bare.
    const group = part => part.prec <= INFIX.Eq.prec ? `(${part.text})` : part.text;
    return { text: `${group(lhs)} ${op} ${rhs.prec === prec ? rhs.text : group(rhs)}`, prec };
  }
  const infixOp = binderProduct ? undefined : INFIX[head];
  // Lean_times flattens right-associated products, including NDArray axes.
  if (head === 'Prod' && infixOp && children.length > 2)
    return children.reduceRight((right, left) => chain(infixOp, [left, right]));
  if (infixOp && children.length >= 2) return chain(infixOp, children);
  const prefix = PREFIX[head];
  if (prefix && children.length === 1) {
    const arg = children[0].prec < prefix.prec ? `(${children[0].text})` : children[0].text;
    return { text: prefix.op + arg, prec: prefix.prec };
  }
  if ((head === 'Square' || head === 'Cube') && children.length === 1) {
    return postfix(children[0], head === 'Square' ? '²' : '³');
  }
  if (head === 'T' && children.length === 1) return postfix(children[0], 'ᵀ');
  if (head === 'Inv' && children.length === 1) return postfix(children[0], '⁻¹', CALL);
  if (head === 'Get' && rawChildren.length >= 2) {
    const base = infix(rawChildren[0]);
    const indexParts = [];
    const pushIndexPart = (part) => {
      // `x[a : b : c]` is stored as `{Slice: [{Colon: [a, b]}, c]}`; print it in
      // source order instead of the generic application `Slice (a : b) c`.
      // A 2-part slice is `a : b`, or `a:` / `:b` when one bound is omitted.
      if (part && typeof part === 'object' && !Array.isArray(part)
        && Object.keys(part).length === 1 && Array.isArray(part.Slice)
        && part.Slice.length === 2) {
        const [stop, step] = part.Slice;
        const colon = stop && typeof stop === 'object' && !Array.isArray(stop)
          && Object.keys(stop).length === 1 && Array.isArray(stop.Colon) && stop.Colon.length === 2
          ? stop.Colon
          : null;
        if (colon) {
          const startText = infix(colon[0]).text;
          const stopText = infix(colon[1]).text;
          const stepText = infix(step).text;
          if (startText && stopText && stepText) {
            indexParts.push(`${startText} : ${stopText} : ${stepText}`);
            return;
          }
        }
        // `x[a : b]` is `{Slice: [a, b]}`. An omitted bound is `""`:
        // `{Slice: [a, ""]}` is `a:`, `{Slice: ["", b]}` is `:b`, and
        // `{Slice: ["", ""]}` is `:`.
        const startText = parenthesize(infix(part.Slice[0]), false);
        const stopText = parenthesize(infix(part.Slice[1]), false);
        if (startText && stopText) {
          indexParts.push(`${startText} : ${stopText}`);
          return;
        }
        indexParts.push(`${startText}:${stopText}`);
        return;
      }
      const rendered = infix(part);
      if (rendered.text) indexParts.push(rendered.text);
    };
    for (const part of rawChildren.slice(1)) {
      // `𝟙[n, n]` is stored as `["$n", "$n"]`. A plain array is that comma list,
      // not an application (`f a`).
      if (Array.isArray(part)) {
        for (const item of part) pushIndexPart(item);
      } else {
        pushIndexPart(part);
      }
    }
    // Indexing binds tighter than application, so `f a[i]` needs no parentheses.
    return { text: `${parenthesize(base, false)}[${indexParts.join(', ')}]`, prec: POST };
  }
  if (head === 'Fun' && rawChildren.length >= 2) {
    const binders = rawChildren.slice(0, -1);
    // A binder slot is recorded at its point of introduction. Display its
    // index at the lambda body, where the final binder has index zero.
    const names = binders.map((binder, i) => binder === '?0'
      ? leafText(`?${binders.slice(i + 1).filter(next => next === '?0').length}`)
      : infix(binder).text);
    const body = infix(rawChildren.at(-1));
    return { text: `fun ${names.join(' ')} ↦ ${body.text}`, prec: 10 };
  }
  if (head === 'Ite' && children.length >= 2) {
    const [cond, thenPart, elsePart] = children;
    const body = elsePart
      ? `if ${cond.text} then ${thenPart.text} else ${elsePart.text}`
      : `if ${cond.text} then ${thenPart.text}`;
    return { text: `(${body})`, prec: ATOM };
  }
  const binder = head === 'Prod' && !binderProduct ? undefined : BINDER[head];
  const binderPrec = NUMERIC_BINDERS.has(head) ? NUMERIC_BINDER_PREC : 10;
  if (binder && children.length >= 2) {
    const [dom, ...rest] = children;
    // `∃ t : Fin d, (i ∈ s)` — parenthesize a loose body. `∀ n, Measurable …` stays bare.
    const logical = head === 'Any' || head === 'All';
    const body = rest.map((part) => logical && part.prec < CALL ? `(${part.text})` : part.text).join(', ');
    return { text: `${binder} ${dom.text}, ${body}`, prec: binderPrec };
  }
  // `v.sum` is `{Sum: [v]}`, a projection. `∑ binder, body` is the two-argument form.
  if (binder && children.length === 1 && head !== 'Sum') return { text: `${binder} ${children[0].text}`, prec: binderPrec };
  // Plain application is Lean juxtaposition. A nested application is an
  // argument, so it is parenthesized (`Reindex (FinSumFinEquiv …) …`).
  // A bare constant stays an atom (`f g`, not `f (g)`).
  const args = children.map((part) => parenthesize(part, false)).join(' ');
  return { text: args ? `${head} ${args}` : head, prec: args ? CALL : ATOM };
}
