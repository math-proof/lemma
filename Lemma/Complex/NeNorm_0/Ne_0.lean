import Lemma.Complex.Eq_0.EqNorm_0
open Complex


@[path]
private lemma main
  {a : ℂ}
-- given
  (h : a ≠ 0) :
-- imply
  ‖a‖ ≠ 0 := by
-- proof
  by_contra h_Eq_0
  have := Eq_0.EqNorm_0 h_Eq_0
  exact h this


-- created on 2018-03-17
-- updated on 2026-12-17
