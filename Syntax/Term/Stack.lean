module
public import Mathlib.LinearAlgebra.Matrix.Defs
public meta section
open Lean


/-!
# Matrix entry notation (Fin-indexed)

Mirrors `Mathlib.LinearAlgebra.Matrix.Notation` under `Syntax/`.
Mathlib's `!![…]` stays the literal grid. This file adds the functional form.

- One-index (`open scoped Matrix`): `[i < n] body`.
  If `body` is a row (`Fin d → α`), this is `Matrix.of fun (i : Fin n) => body`; if
  `body` is an entry, it is the vector `fun (i : Fin n) => body : Fin n → α`.
  Groups stack, so `[i < m][j < n] f i j` is the 2-D matrix `Matrix.ofFun m n f`
  (equivalently `[j < n][i < m] f i j` is its transpose).

The syntax is `scoped` in namespace `Matrix` so it does not fight Tensor stack sugar
`[i < n] body` from `Syntax.Data.Tensor.Stack` (unscoped). Prefer not to
`open scoped Matrix` in the same file that also imports the Tensor stack syntax.
-/

namespace Matrix

/--
`[i < n] body` → `Matrix.of (fun (i : Fin n) => body)` when `body` is a row
(`Fin d → α`), otherwise the vector `fun (i : Fin n) => body : Fin n → α`.

Keeping the `Matrix.of` head for rows preserves the `Matrix` type in instance search
(e.g. `HMul`), while the entry form yields a plain `Fin n`-indexed family.

Adjacent groups `[i < m][j < n] f i j` expand directly to
`Matrix.of fun (i : Fin m) (j : Fin n) => f i j`, definitionally equal to `Matrix.ofFun m n f`.

Example (needs `open scoped Matrix`):
`θ = [i < n] ((i : ℝ) • τ)` elaborates at expected type `ℝ ^ (n × d)`.
-/
scoped syntax (name := matrixOfRows) "[" binderIdent "<" term "]" term:67 : term

-- Give Lean both binders at once so the expected matrix entry type reaches the body.
macro_rules (kind := matrixOfRows)
  | `([$i:ident < $m:term] [$j:ident < $n:term] $body) =>
    `(Matrix.of fun ($i : Fin $m) ($j : Fin $n) => $body)
  | `([$i:ident < $m:term] [_ < $n:term] $body) =>
    `(Matrix.of fun ($i : Fin $m) (_ : Fin $n) => $body)
  | `([_ < $m:term] [$j:ident < $n:term] $body) =>
    `(Matrix.of fun (_ : Fin $m) ($j : Fin $n) => $body)
  | `([_ < $m:term] [_ < $n:term] $body) =>
    `(Matrix.of fun (_ : Fin $m) (_ : Fin $n) => $body)

open Lean Elab Term Meta in
elab_rules : term
  | `([$i:binderIdent < $n:term] $body) => do
    let lam ← match i with
      | `(binderIdent| $id:ident) => `(fun ($id : Fin $n) => $body)
      | _ => `(fun (_ : Fin $n) => $body)
    let fn ← elabTerm lam none
    let .forallE _ _ cod _ ← inferType fn | throwUnsupportedSyntax
    if (← whnf cod).isForall then
      elabTerm (← `(Matrix.of $(← exprToSyntax fn))) none
    else
      pure fn

end Matrix
