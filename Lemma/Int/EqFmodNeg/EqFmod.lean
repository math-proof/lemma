import Lemma.Int.Any_Eq_Mul.EqFmod
import Lemma.Int.Neg.is.Eq
import Lemma.Int.NegMul.eq.MulNeg
import Lemma.Int.EqFmod.Any_Eq_Mul
open Int


@[path]
private lemma main
  {n d : ℤ}
-- given
  (h : n.fmod d = 0) :
-- imply
  (-n).fmod d = 0 := by
-- proof
  have := Any_Eq_Mul.EqFmod h
  let ⟨k, h_Eq⟩ := this
  have := Neg.of.Eq h_Eq
  rw [NegMul.eq.MulNeg] at this
  apply EqFmod.Any_Eq_Mul
  use -k


-- created on 2025-03-30
-- updated on 2026-12-30
