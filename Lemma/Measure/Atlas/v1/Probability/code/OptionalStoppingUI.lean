module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Probability.code.OptionalStoppingUI
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[optional_stopping_uniformly_integrable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/OptionalStoppingUI.lean)
-/
@[path]
private lemma main
  {m0 : MeasurableSpace Ω}
  {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}
  {M : ℕ → Ω → ℝ}
  {τ : Ω → ℕ}
-- given
  (hmart : Submartingale M ℱ μ)
  (hui : UniformIntegrable M 1 μ)
  (hτ : IsStoppingTime ℱ (fun ω => (τ ω : ℕ∞))) :
-- imply
  UniformIntegrable (fun n ω => M (min (τ ω) n) ω) 1 μ :=
-- proof
  optional_stopping_alt_ui_preserved hmart hui hτ


-- created on 2026-10-23
-- updated on 2026-12-30