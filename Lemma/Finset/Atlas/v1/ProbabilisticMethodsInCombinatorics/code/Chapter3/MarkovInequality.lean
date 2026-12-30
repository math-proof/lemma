module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open MeasureTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[markov_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter3/MarkovInequality.lean)
-/
@[path]
private lemma main
  {m : MeasurableSpace Ω}
  {μ : Measure Ω}
  {X : Ω → ℝ}
  {a : ℝ}
-- given
  (hX_nonneg : 0 ≤ᵐ[μ] X)
  (hX_int : Integrable X μ)
  (ha : 0 < a) :
-- imply
  μ.real {ω | a ≤ X ω} ≤ (∫ ω, X ω ∂μ) / a := by
-- proof
  rw [le_div_iff₀ ha]
  have h := mul_meas_ge_le_integral_of_nonneg hX_nonneg hX_int a
  linarith


-- created on 2026-10-23
-- updated on 2026-12-30