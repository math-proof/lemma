import Lemma.Int.EqFDiv.In_IccAdd_10.Lt_0
open Nat Int


@[path]
private lemma main
  {n d : ℤ}
-- given
  (h₀ : d < 0)
  (h₁ : n ∈ Icc (d + 1) 0) :
-- imply
  n.fmod d = n := by
-- proof
  rw [FMod.eq.Sub_MulFDiv]
  apply EqSub.of.Eq_Add
  rw [Add.comm]
  apply Eq_Add.of.EqSub
  rw [Sub.eq.Zero]
  have := EqFDiv.In_IccAdd_10.Lt_0 h₀ h₁
  rw [this]
  simp


-- created on 2025-03-29
-- updated on 2025-03-30
