import Mathlib.Data.Nat.Cast.Defs
import Def.Nat.Matrix_FinAdd
import Lemma.Fin.OfSplit.eq.Ite_Mul2
import Lemma.Nat.Delta_OfSplit.eq.Delta_ToSplit
open Fin Matrix Nat


/--
Entrywise form of the even/odd gather: `d.interleave i j` is the Kronecker delta
of `i` and `j.toSplit`.
-/
@[path]
private lemma main
  [NatCast α]
  {d : ℕ}
-- given
  (i j : Fin (d + d)) :
-- imply
  d.interleave (α := α) i j = (KroneckerDelta (i : ℕ) (j.toSplit : ℕ) : α) := by
-- proof
  have hof :
    d.interleave (α := α) i j = (KroneckerDelta (j : ℕ) (i.ofSplit : ℕ) : α) := by
    simp only [Nat.interleave, Matrix.of_apply, OfSplit.eq.Ite_Mul2]
    split_ifs <;> rfl
  rw [hof]
  exact congrArg (fun n : ℕ => (n : α)) (Delta_OfSplit.eq.Delta_ToSplit i j)


-- created on 2026-11-29
-- updated on 2026-12-11
