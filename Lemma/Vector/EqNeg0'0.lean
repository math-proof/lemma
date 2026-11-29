import Lemma.Int.EqNeg0'0
import Instance.Data.Vector.Vector
open Vector Int


@[path]
private lemma main
  [AddGroupWithOne α]
  {n : ℕ} :
-- imply
  -((0 : ℕ) : List.Vector α n) = 0 := by
-- proof
  rw [Nat.cast_zero]
  ext i
  rw [GetNeg.eq.NegGet.fin]
  rw [EqGet0_0.fin]
  apply EqNeg0'0

@[path]
private lemma Fun
  [AddGroupWithOne α]
  {n : ℕ} :
-- imply
  -((0 : ℕ) : Fin n → α) = 0 := by
-- proof
  rw [Nat.cast_zero]
  ext i
  simp


-- created on 2026-09-04
-- updated on 2026-11-29
