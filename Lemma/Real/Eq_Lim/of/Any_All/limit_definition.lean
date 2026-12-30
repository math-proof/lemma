import Lemma.Real.EqLim.is.All_Any_All_LtAbsSub
open Real


@[path]
private lemma main
-- given
  (f : ℤ → ℝ)
  (a : ℝ)
  (h : ∀ ε > 0, ∃ N : ℤ, ∀ x | x ≥ N + 1, |f x - a| < ε) :
-- imply
  lim[x → ∞] f x = a := by
-- proof
  apply EqLim.of.All_Any_All_LtAbsSub.εNPos
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨max N 1, lt_max_of_lt_right zero_lt_one, fun x hx => hN x (by grind)⟩


-- created on 2026-09-26
-- updated on 2026-12-29
