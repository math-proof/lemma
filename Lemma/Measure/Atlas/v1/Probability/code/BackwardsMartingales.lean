module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Def.Probability.BackwardsMartingales
public import Structure.TheoryOfProbability3.IsBackwardsMartingale.Integrable.All.All_MEq_Get
open MeasureTheory Filter TheoryOfProbability3
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology


public abbrev TheoryOfProbability3.DecreasingFiltration.tailAlgebra_le
  {m₀ : MeasurableSpace Ω}
  {ℱ : DecreasingFiltration Ω m₀} :
-- imply
  ℱ.tailAlgebra ≤ m₀ :=
-- proof
  le_trans (iInf_le _ 0) (ℱ.le' 0)

/--
[DecreasingFiltration.tailAlgebra_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/BackwardsMartingales.lean)
-/
@[path]
private lemma main
  {m₀ : MeasurableSpace Ω}
  {ℱ : DecreasingFiltration Ω m₀} :
-- imply
  ℱ.tailAlgebra ≤ m₀ :=
-- proof
  TheoryOfProbability3.DecreasingFiltration.tailAlgebra_le (ℱ := ℱ)


public abbrev TheoryOfProbability3.DecreasingFiltration.tailAlgebra_le_seq
  {m₀ : MeasurableSpace Ω}
  {ℱ : DecreasingFiltration Ω m₀}
  {n : ℕ} :
-- imply
  ℱ.tailAlgebra ≤ ℱ.seq n :=
-- proof
  iInf_le _ n

/--
[DecreasingFiltration.tailAlgebra_le_seq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/BackwardsMartingales.lean)
-/
@[path]
private lemma tailAlgebra_le_seq_path
  {m₀ : MeasurableSpace Ω}
  {ℱ : DecreasingFiltration Ω m₀}
  {n : ℕ} :
-- imply
  ℱ.tailAlgebra ≤ ℱ.seq n :=
-- proof
  TheoryOfProbability3.DecreasingFiltration.tailAlgebra_le_seq (ℱ := ℱ) (n := n)


public abbrev TheoryOfProbability3.IsBackwardsMartingale.integrable
  {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {M : ℕ → Ω → ℝ}
  {ℱ : DecreasingFiltration Ω m₀}
  {n : ℕ}
-- given
  (h : IsBackwardsMartingale M ℱ μ) :
-- imply
  Integrable (M n) μ := by
-- proof
  exact (integrable_congr (h.condExp_ae_eq n)).mpr integrable_condExp

/--
[IsBackwardsMartingale.integrable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/BackwardsMartingales.lean)
-/
@[path]
private lemma integrable_path
  {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {M : ℕ → Ω → ℝ}
  {ℱ : DecreasingFiltration Ω m₀}
  {n : ℕ}
-- given
  (h : IsBackwardsMartingale M ℱ μ) :
-- imply
  Integrable (M n) μ :=
-- proof
  TheoryOfProbability3.IsBackwardsMartingale.integrable (ℱ := ℱ) (n := n) h


public abbrev TheoryOfProbability3.IsBackwardsMartingale.uniformIntegrable
  {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {M : ℕ → Ω → ℝ}
  {ℱ : DecreasingFiltration Ω m₀}
-- given
  (h : IsBackwardsMartingale M ℱ μ) :
-- imply
  UniformIntegrable M 1 μ :=
-- proof
  (h.integrable_zero.uniformIntegrable_condExp ℱ.le').ae_eq
    (fun n => (h.condExp_ae_eq n).symm)

/--
[IsBackwardsMartingale.uniformIntegrable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/BackwardsMartingales.lean)
-/
@[path]
private lemma uniformIntegrable_path
  {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {M : ℕ → Ω → ℝ}
  {ℱ : DecreasingFiltration Ω m₀}
-- given
  (h : IsBackwardsMartingale M ℱ μ) :
-- imply
  UniformIntegrable M 1 μ :=
-- proof
  TheoryOfProbability3.IsBackwardsMartingale.uniformIntegrable (ℱ := ℱ) h


public abbrev TheoryOfProbability3.condExp_antitone_limit_eq
  {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {g : Ω → ℝ}
  {m : ℕ → MeasurableSpace Ω}
-- given
  (h_m : ∀ n, m n ≤ m₀)
  (h_g : Integrable g μ)
  (h : Ω → ℝ)
  (h_ae : ∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | m n] ω) atTop (𝓝 (h ω)))
  (h_int : Integrable h μ)
  (h_meas : StronglyMeasurable[⨅ n, m n] h) :
-- imply
  h =ᵐ[μ] μ[g | ⨅ n, m n] := by
-- proof
  have hm_inf_le : ⨅ n, m n ≤ m₀ := le_trans (iInf_le _ 0) (h_m 0)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_inf_le h_g
    (fun s _ _ => h_int.integrableOn) ?_ h_meas.aestronglyMeasurable
  intro s hs hμs
  have hs_n : ∀ n, MeasurableSet[m n] s := fun n => (iInf_le m n) s hs
  have hint_eq : ∀ n, ∫ x in s, μ[g | m n] x ∂μ = ∫ x in s, g x ∂μ :=
    fun n => setIntegral_condExp (h_m n) h_g (hs_n n)
  have hui : UniformIntegrable (fun n => (μ[g | m n] : Ω → ℝ)) 1 μ :=
    h_g.uniformIntegrable_condExp (ℱ := m) h_m
  have haem : ∀ n, AEStronglyMeasurable (fun ω => μ[g | m n] ω) μ :=
    fun n => (stronglyMeasurable_condExp (m := m n)).aestronglyMeasurable.mono (h_m n)
  have hL1 : Tendsto (fun n => eLpNorm ((fun ω => μ[g | m n] ω) - h) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top haem
      (memLp_one_iff_integrable.mpr h_int) hui.1
      (tendstoInMeasure_of_tendsto_ae haem h_ae)
  exact tendsto_nhds_unique
    ((tendsto_setIntegral_of_L1' h (Filter.Eventually.of_forall fun n => integrable_condExp)
      hL1 s).congr hint_eq)
    tendsto_const_nhds
/- Existence of an a.e. limit for conditional expectations along a decreasing
sequence of σ-algebras. Given any integrable `g` and antitone `m : ℕ →
MeasurableSpace Ω` with `m n ≤ m₀`, there exists an integrable function `h`
measurable with respect to `⨅ n, m n` such that `μ[g | m n] → h` `μ`-a.e. -/

/--
[condExp_antitone_limit_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/BackwardsMartingales.lean)
-/
@[path]
private lemma condExp_antitone_limit_eq_path
  {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {g : Ω → ℝ}
  {m : ℕ → MeasurableSpace Ω}
-- given
  (h_m : ∀ n, m n ≤ m₀)
  (h_g : Integrable g μ)
  (h : Ω → ℝ)
  (h_ae : ∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | m n] ω) atTop (𝓝 (h ω)))
  (h_int : Integrable h μ)
  (h_meas : StronglyMeasurable[⨅ n, m n] h) :
-- imply
  h =ᵐ[μ] μ[g | ⨅ n, m n] :=
-- proof
  TheoryOfProbability3.condExp_antitone_limit_eq (h_m := h_m) (h_g := h_g) (h := h)
    (h_ae := h_ae) (h_int := h_int) (h_meas := h_meas)


-- created on 2026-10-23
-- updated on 2026-12-14
