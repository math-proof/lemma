module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Probability.code.DoobDecomposition
open MeasureTheory Filter DoobDecomposition
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[predictablePart_mono_of_submartingale](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/DoobDecomposition.lean)
-/
@[path]
private lemma main
  {m0 : MeasurableSpace Ω}
  {μ : Measure Ω}
  {ℱ : Filtration ℕ m0}
  {f : ℕ → Ω → ℝ}
  {n : ℕ}
-- given
  (hf : Submartingale f ℱ μ) :
-- imply
  predictablePart f ℱ μ n ≤ᵐ[μ] predictablePart f ℱ μ (n + 1) := by
-- proof
  have key : (0 : Ω → ℝ) ≤ᵐ[μ] μ[f (n + 1) - f n | ℱ n] :=
    hf.condExp_sub_nonneg (Nat.le_succ n)
  filter_upwards [key] with ω hω
  simp only [predictablePart, Finset.sum_apply, Finset.sum_range_succ, Pi.zero_apply] at hω ⊢
  linarith


/--
[predictablePart_mono_of_submartingale](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/DoobDecomposition.lean)
-/
public abbrev DoobDecomposition.predictablePart_mono_of_submartingale := @_root_.main



/--
[doob_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/DoobDecomposition.lean)
-/
@[path]
private lemma doob_decomposition_path
  {m0 : MeasurableSpace Ω}
  {μ : Measure Ω}
  {ℱ : Filtration ℕ m0}
  {f : ℕ → Ω → ℝ}
  [SigmaFiniteFiltration μ ℱ]
-- given
  (hf : Submartingale f ℱ μ) :
-- imply
  Martingale (martingalePart f ℱ μ) ℱ μ ∧ (predictablePart f ℱ μ 0 = 0) ∧ StronglyAdapted ℱ (fun n => predictablePart f ℱ μ (n + 1)) ∧ (∀ n, predictablePart f ℱ μ n ≤ᵐ[μ] predictablePart f ℱ μ (n + 1)) ∧ (martingalePart f ℱ μ + predictablePart f ℱ μ = f) :=
-- proof
  ⟨martingale_martingalePart hf.stronglyAdapted hf.integrable,
    predictablePart_zero,
    stronglyAdapted_predictablePart,
    fun n => main hf,
    martingalePart_add_predictablePart ℱ μ f⟩


-- created on 2026-10-23
-- updated on 2026-12-30