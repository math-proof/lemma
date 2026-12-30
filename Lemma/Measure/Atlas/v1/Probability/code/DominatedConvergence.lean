module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Probability.code.DominatedConvergence
open MeasureTheory Filter
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[dominated_convergence_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/DominatedConvergence.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup G]
  [NormedSpace ℝ G]
  {m : MeasurableSpace α}
  {μ : Measure α}
  {F : ℕ → α → G}
  {f : α → G}
  {bound : α → ℝ}
-- given
  (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
  (h_bound_int : Integrable bound μ)
  (h_bound : ∀ n, ∀ᵐ a ∂μ, ‖F n a‖ ≤ bound a)
  (h_lim : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (nhds (f a))) :
-- imply
  Tendsto (fun n => ∫ a, F n a ∂μ) atTop (nhds (∫ a, f a ∂μ)) :=
-- proof
  tendsto_integral_of_dominated_convergence bound hF_meas h_bound_int h_bound h_lim


-- created on 2026-10-23
-- updated on 2026-12-30