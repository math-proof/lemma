module
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Def.ListNat.Type
public import Structure.Torch.Tensor.FunctionSize
public import Structure.Tensor.FunctionFinProd
public meta section
open Lean


/-!
# Matrix column selection and axis insertion

`A[:, j]` selects a column and `A[:, _]` inserts a singleton axis.
-/

namespace Matrix

/-- NumPy column `V[:, j]` of a matrix or batched matrix: selects column `j` as
`Matrix.col V j`. For `V : Matrix m n α`, this is `fun i => V i j : m → α`; for a
batched receiver `X : Fin b → Matrix (Fin m) (Fin n) α`, `X[:, i]` is
`Matrix.col X i : Matrix (Fin b) (Fin n) α` with `(X[:, i]) p j = X p i j`. -/
syntax:max (name := matrixCol) term noWs "[:" ", " withoutPosition(term:60) "]" : term

open Lean Elab Term Meta in
elab_rules : term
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
    elabTerm (← `(Matrix.col $x $j)) none

/-- For `X : α ^ (m × n)`, `X[:, _]` inserts a singleton axis and returns
an `NDArray` of shape `[m, 1, n]`. Import `Instance.Coe.Tensor.Function_Matrix_Fin`
to view it as `Fin m → α ^ (1 × n)`.

For `X : Torch.Tensor α (g :: s)`, the same notation gives `X.unsqueeze 1`
of shape `g :: 1 :: s`. Import `Def.Tensor.Tensor_InsertIdx.Nat` for this operation. -/
syntax:max (name := matrixRowUnsqueeze) (priority := high + 1)
  term noWs "[:" ", " "_" "]" : term

open Lean Elab Term Meta in
elab_rules : term
  | `($x[:, _]) => do
    withFreshMacroScope do
      let saved ← saveState
      let tensor? ← try
          let receiver ← withoutErrToSorry <| elabTerm x none
          let type ← whnfR (← instantiateMVars (← inferType receiver))
          if type.isAppOfArity ``Torch.Tensor 2 then pure (some receiver) else pure none
        catch _ => pure none
      if let some tensor := tensor? then
        return ← elabTerm (← `(($(← exprToSyntax tensor)).unsqueeze 1)) none
      saved.restore
      -- Keep the coercion visible to the batch multiplication lemmas when available.
      if (← getEnv).contains `instCoeBatchMatrixNDArray then
        let inst := mkCIdent `instCoeBatchMatrixNDArray
        return ← elabTerm (← `(@Coe.coe _ _ $inst
          (fun i => Matrix.of fun (_ : Fin 1) j => $x i j))) none
      -- The same row-major indexing as three nested NDArray.Stack calls, without
      -- importing tensor instances into every matrix notation consumer.
      elabTerm (← `((fun {m n : Nat} {α : Type _} (A : Matrix (Fin m) (Fin n) α) =>
        (⟨fun k =>
          let k : Fin (m * (1 * (n * 1))) := k
          A k.divNat k.modNat.modNat.divNat⟩ : NDArray α [m, 1, n])) $x)) none

end Matrix
