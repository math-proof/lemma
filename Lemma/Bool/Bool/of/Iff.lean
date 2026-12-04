import Lemma.Bool.Imp.of.Iff
import Lemma.Bool.Imp.is.Bool.eq.MulBoolS
open Bool Nat


@[path]
private lemma main
  [Decidable p]
  [Decidable q]
-- given
  (h : p ↔ q) :
-- imply
  Bool.toNat p = Bool.toNat q := by
-- proof
  have := Imp.of.Iff h
  have h₀ := Bool.eq.MulBoolS.of.Imp this
  have := Imp.of.Iff h.symm
  have h₁ := Bool.eq.MulBoolS.of.Imp this
  rw [mul_comm] at h₁
  exact h₀.trans h₁.symm


-- created on 2018-01-29
-- updated on 2026-12-04
