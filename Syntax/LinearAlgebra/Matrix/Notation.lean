module

public meta import Lean
public import Theorem.LinearAlgebra.Matrix.OfFun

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

Adjacent groups stack: `[i < m][j < n] f i j` elaborates the inner `[j < n] f i j` as the
row `fun j => f i j` and the outer group as `Matrix.of fun i => fun j => f i j`, which is
`Matrix.ofFun m n f` up to definitional equality.

Example (needs `open scoped Matrix`):
`θ = [i < n] ((i : ℝ) • τ)` elaborates at expected type `ℝ ^ [n, d]`.
-/
scoped syntax (name := matrixOfRows) "[" binderIdent "<" term "]" term:67 : term

open Lean Elab Term Meta in
/--
Elaborate `[i < n] body` as the matrix `Matrix.of (fun i => body)` when `body` is a row,
and as the vector `fun i => body` when it is an entry. Keeping the `Matrix.of` head for
rows preserves the `Matrix` type in instance search (e.g. `HMul`).
-/
@[term_elab matrixOfRows]
def elabMatrixOfRows : TermElab := fun stx expectedType? => do
  let (iName, n, body) ← match stx with
    | `([$i:ident < $n:term] $body) => pure (i.getId, n, body)
    | `([_ < $n:term] $body) => pure (`_, n, body)
    | _ => throwUnsupportedSyntax
  let nTy ← elabTerm (← `(Fin $n)) none
  -- When the expected type is `Fin n → _`, elaborate the body at that codomain.
  let bodyTy? ← match expectedType? with
    | none => pure none
    | some ty => do
      match ← whnf ty with
      | .forallE _ dom cod _ => if ← isDefEq dom nTy then pure (some cod) else pure none
      | _ => pure none
  -- Row iff the body is a function. Prefer the expected codomain; otherwise probe the body.
  let isRow ← match bodyTy? with
    | some ty => pure (← whnf ty).isForall
    | none => do
      let saved ← saveState
      let r ← try
          withLocalDeclD iName nTy fun _ => do
            let b ← withoutErrToSorry <| elabTerm body none
            pure (← whnf (← inferType b)).isForall
        catch ex =>
          if let .internal id _ := ex then
            if id == postponeExceptionId then throw ex
          pure true
      saved.restore
      pure r
  let lam ← match stx with
    | `([$i:ident < $n:term] $body) => `(fun ($i : Fin $n) => $body)
    | `([_ < $n:term] $body) => `(fun (_ : Fin $n) => $body)
    | _ => throwUnsupportedSyntax
  if isRow then
    elabTerm (← `(Matrix.of ($lam))) expectedType?
  else
    elabTerm lam expectedType?

/-- NumPy column `V[:, j]` of a matrix or batched matrix: selects column `j` as
`Matrix.col V j`. For `V : Matrix m n α`, this is `fun i => V i j : m → α`; for a
batched receiver `X : Fin b → Matrix (Fin m) (Fin n) α`, `X[:, i]` is
`Matrix.col X i : Matrix (Fin b) (Fin n) α` with `(X[:, i]) p j = X p i j`. -/
syntax:max (name := matrixCol) term noWs "[:" ", " withoutPosition(term:60) "]" : term

open Lean Elab Term Meta in
/--
`V[:, j]` → `Matrix.col V j`.
For `V : Matrix m n α`, this is the column `fun i => V i j : m → α`; for a batched
receiver `X : Fin b → Matrix (Fin m) (Fin n) α`, `X[:, i]` is
`Matrix.col X i : Matrix (Fin b) (Fin n) α` with `(X[:, i]) p j = X p i j`.

The column is elaborated without an expected type and then checked against the
expected type, so entry and matrix coercions can apply recursively at the slice.
-/
@[term_elab matrixCol]
meta def elabMatrixCol : TermElab := fun stx expectedType? => do
  match stx with
  | `($x[:, $j]) => do
    let saved ← saveState
    let type? ← try
        let receiver ← withoutErrToSorry <| elabTerm x none
        -- `whnf`, not `whnfR`: `Matrix` is a semireducible `def` (`m → n → α`).
        pure (some (← whnf (← instantiateMVars (← inferType receiver))))
      catch _ => pure none
    saved.restore
    if let some type := type? then
      if type.isMVar then tryPostpone
      let isMatrixLike ← match type with
        | .forallE _ _ cod _ => pure (← whnf cod).isForall
        | _ => pure false
      unless isMatrixLike do throwUnsupportedSyntax
    let t ← elabTerm (← `(Matrix.col $x $j)) none
    ensureHasType expectedType? t
  | _ => throwUnsupportedSyntax

@[app_unexpander Matrix.col]
meta def col.unexpand : PrettyPrinter.Unexpander
  | `($_ $A $j) => `($A[:, $j])
  | _ => throw ()

/--
Torch `torch.unsqueeze(1)` / NumPy newaxis (`None`) analogue for a matrix, using the Lean
`_` shorthand: `Q[:, _]` inserts a singleton row axis between the row and column axes. For
`Q : α ^ [n, d]`, it elaborates to
`fun i => Matrix.of fun (_ : Fin 1) j => Q i j : Fin n → α ^ [1, d]`, so the entry
`(Q[:, _] i) 0 j` is definitionally `Q i j`.
-/
syntax:max (name := matrixRowUnsqueeze) (priority := high + 1)
  term noWs "[:" ", " "_" "]" : term

open Lean Elab Term Meta in
/--
`Q[:, _]` → `fun i => Matrix.of fun (_ : Fin 1) j => Q i j`.
-/
@[term_elab matrixRowUnsqueeze]
meta def elabMatrixRowUnsqueeze : TermElab := fun stx expectedType? => do
  match stx with
  | `($x[:, _]) => do
    let saved ← saveState
    let type? ← try
        let receiver ← withoutErrToSorry <| elabTerm x none
        -- `whnf`, not `whnfR`: `Matrix` is a semireducible `def` (`m → n → α`).
        pure (some (← whnf (← instantiateMVars (← inferType receiver))))
      catch _ => pure none
    saved.restore
    if let some type := type? then
      if type.isMVar then tryPostpone
      match type with
      | .forallE _ _ (.forallE _ _ _ _) _ => pure ()
      | _ => throwUnsupportedSyntax
    withFreshMacroScope do
      elabTerm (← `(fun i => Matrix.of fun (_ : Fin 1) j => $x i j)) expectedType?
  | _ => throwUnsupportedSyntax

end Matrix
