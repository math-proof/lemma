module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open MeasureTheory ProbabilityTheory Filter Finset Topology
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[strong_law_of_large_numbers_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/StrongLaw.lean)
-/
@[path]
private lemma main
  {m : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω}
  {X : ℕ → Ω → ℝ}
-- given
  (hint : Integrable (X 0) μ)
  (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
  (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
-- imply
  ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, X i ω) / (n : ℝ)) atTop (𝓝 (∫ x, X 0 x ∂μ)) := by
-- proof
  have h := ProbabilityTheory.strong_law_ae X hint hindep hident
  filter_upwards [h] with ω hω
  simp only [smul_eq_mul] at hω
  exact hω.congr (fun n => by ring)


/--
[strong_law_of_large_numbers_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/StrongLaw.lean)
-/
public abbrev StrongLaw.strong_law_of_large_numbers_real := @_root_.main



/--
[textbook_strong_law_ae](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/StrongLaw.lean)
-/
@[path]
private lemma textbook_strong_law_ae_path
  {m : MeasurableSpace Ω}
  {μ : MeasureTheory.Measure Ω}
  {X : ℕ → Ω → ℝ}
-- given
  (hint : Integrable (X 0) μ)
  (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
  (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
-- imply
  ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, X i ω) / (n : ℝ)) atTop (𝓝 (∫ x, X 0 x ∂μ)) :=
-- proof
  main hint hindep hident


-- created on 2026-10-23
-- updated on 2026-12-30