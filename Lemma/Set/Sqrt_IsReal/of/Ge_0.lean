import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Notation.Analysis.Complex.Complexes
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {x : ℝ}
-- given
  (h₀ : x ≥ 0) :
-- imply
  (√x : ℂ) ∈ Set.range Complex.ofReal ∧ √x ^ 2 = x :=
-- proof
  ⟨⟨√x, rfl⟩, Real.sq_sqrt h₀⟩


-- created on 2021-04-11
-- updated on 2026-10-26
