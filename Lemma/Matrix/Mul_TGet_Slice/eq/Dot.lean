import Initialize.Tactic.Attr.Basic
import Instance.LinearAlgebra.Matrix.FunSlice
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix
open scoped Matrix


/--
The `j`-th entry of the dot product of a vector `Q` with the transposed row-slice
`K[start:stop]` is the dot product of `Q` with the row `K[start + j]`:

\[
\bigl(Q \mathbin{ᵥ\!*} (K[start{:}stop])^{\top}\bigr)_j = Q \bullet K_{start + j}.
\]
-/
@[path]
private lemma main
  [Semiring α]
  {start stop : ℕ}
-- given
  (Q : Fin d → α)
  (K : ℕ → Fin d → α)
  (j : Fin ((stop : ℤ).toNat - (start : ℤ).toNat)) :
-- imply
  (Q ᵥ* ((K[start:stop] : α ^ [(stop : ℤ).toNat - (start : ℤ).toNat, d]))ᵀ) j =
    Q ⬝ᵥ K (start + (j : ℕ)) := by
-- proof
  simp only [vecMul, dotProduct, Function.getSlice, FunSlice.slice, Int.toNat_natCast,
    Matrix.transpose, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  omega


-- created on 2026-11-30
