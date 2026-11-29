import Def.LinearAlgebra.Matrix.Interleave
import Lemma.Fin.OfSplit.eq.Ite_Mul2
import Lemma.Nat.Delta_OfSplit.eq.Delta_ToSplit
open Fin Matrix Nat


/--
Entrywise form of the even/odd gather: `interleave d k j` is the Kronecker delta
of `k` and `j.toSplit`.
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (k j : Fin (d + d)) :
-- imply
  Matrix.interleave d k j = (KroneckerDelta (k : ℕ) (j.toSplit : ℕ) : ℝ) := by
-- proof
  have hof :
    Matrix.interleave d k j = (KroneckerDelta (j : ℕ) (k.ofSplit : ℕ) : ℝ) := by
    simp only [Matrix.interleave, Matrix.of_apply, OfSplit.eq.Ite_Mul2]
    split_ifs <;> rfl
  rw [hof]
  exact congrArg (fun n : ℕ => (n : ℝ)) (Delta_OfSplit.eq.Delta_ToSplit k j)


-- created on 2026-11-29
