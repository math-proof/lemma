module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open MeasureTheory Filter ENNReal Topology
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[monotone_convergence_theorem'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/MonotoneConvergence.lean)
-/
@[path]
private lemma main
  [MeasurableSpace α]
  {μ : Measure α}
  {f : ℕ → α → ENNReal}
  {E : Set α}
-- given
  (hf : ∀ n, Measurable (f n))
  (h_mono : Monotone f)
  (_hE : MeasurableSet E) :
-- imply
  Measurable (fun x => ⨆ n, f n x) ∧ (∫⁻ x in E, (⨆ n, f n x) ∂μ = ⨆ n, ∫⁻ x in E, f n x ∂μ) ∧ Tendsto (fun n => ∫⁻ x in E, f n x ∂μ) atTop (𝓝 (∫⁻ x in E, (⨆ n, f n x) ∂μ)) := by
-- proof
  refine ⟨Measurable.iSup hf, lintegral_iSup hf h_mono, ?_⟩
  rw [lintegral_iSup hf h_mono]
  apply tendsto_atTop_iSup
  intro i j hij
  exact lintegral_mono (h_mono hij)


-- created on 2026-10-23
-- updated on 2026-12-30