import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Notation.Analysis.Complex.Complexes
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {x : ℝ}
-- given
  (h₀ : x > 0) :
-- imply
  (√x : ℂ) ∈ Set.range Complex.ofReal ∧ 0 < √x :=
-- proof
  ⟨⟨√x, rfl⟩, Real.sqrt_pos.mpr h₀⟩


-- created on 2021-04-20
-- updated on 2026-10-26
