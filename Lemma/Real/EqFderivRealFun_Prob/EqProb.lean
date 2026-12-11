import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Class.Dynamics.MarkovDecisionProcess
import Initialize.Tactic.Attr.Basic
open MeasureTheory ProbabilityTheory Topology PolicyGradient


/--
Where `π_θ(u | x) = 0` (a global minimum of `θ ↦ π_θ(u | x)`), its derivative vanishes.
Continuous-action counterpart of `Random.Fderiv_FunProbPol.eq.Zero.of.ProbPolEq0`.
-/
@[path]
private lemma main
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace S] [ReferenceMeasure A]
  {π : Policy Θ S A} [StochasticPolicy π]
  {θ : Θ}
  {sₜ : S}
  {aₜ : A}
-- given
  (h₀ : π.prob θ sₜ aₜ = 0) :
-- imply
  fderiv ℝ (fun θ' => π.prob θ' sₜ aₜ) θ = 0 := by
-- proof
  refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun θ' => ?_)
  show π.prob θ sₜ aₜ ≤ π.prob θ' sₜ aₜ
  rw [h₀]
  exact (inferInstance : StochasticPolicy π).nonneg θ' sₜ aₜ


-- created on 2026-10-20
-- updated on 2026-12-11