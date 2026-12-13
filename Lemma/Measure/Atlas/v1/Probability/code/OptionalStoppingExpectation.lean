import Initialize.Tactic.Attr.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Notation
open MeasureTheory
open scoped ProbabilityTheory


/--
[Submartingale.expected_stoppedValue_mono_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/OptionalStoppingExpectation.lean)
-/
@[path]
private lemma main
  {m0 : MeasurableSpace Ω}
  {μ : Measure Ω}
  {𝒢 : Filtration ℕ m0} [SigmaFiniteFiltration μ 𝒢]
  {f : ℕ → Ω → ℝ}
  {τ π : Ω → ℕ∞}
  {N : ℕ}
-- given
  (h : Submartingale f 𝒢 μ)
  (hτ : IsStoppingTime 𝒢 τ)
  (hπ : IsStoppingTime 𝒢 π)
  (hle : τ ≤ π)
  (hbdd : ∀ ω, π ω ≤ N) :
-- imply
  μ[stoppedValue f τ] ≤ μ[stoppedValue f π] := by
-- proof
  rw [← sub_nonneg, ← integral_sub', stoppedValue_sub_eq_sum' hle hbdd]
  ·
    simp only [Finset.sum_apply]
    have hmeas : ∀ i, MeasurableSet[𝒢 i] {ω : Ω | τ ω ≤ (i : ℕ∞) ∧ (i : ℕ∞) < π ω} := by
      intro i
      have hset : {ω : Ω | τ ω ≤ (i : ℕ∞) ∧ (i : ℕ∞) < π ω} =
          {ω : Ω | τ ω ≤ (i : ℕ∞)} ∩ {ω : Ω | π ω ≤ (i : ℕ∞)}ᶜ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
        exact and_congr_right fun _ => lt_iff_not_ge
      rw [hset]
      exact (hτ i).inter (hπ i).compl
    rw [integral_finsetSum]
    ·
      refine Finset.sum_nonneg fun i _ => ?_
      erw [integral_indicator (𝒢.le _ _ (hmeas _)), integral_sub', sub_nonneg]
      · exact h.setIntegral_le (Nat.le_succ i) (hmeas _)
      · exact (h.integrable _).integrableOn
      · exact (h.integrable _).integrableOn
    ·
      intro i _
      exact ((h.integrable _).sub (h.integrable _)).indicator
        (𝒢.le _ _ (hmeas _))
  · exact h.integrable_stoppedValue hπ hbdd
  · exact h.integrable_stoppedValue hτ (fun ω => (hle ω).trans (hbdd ω))

/--
[Supermartingale.expected_stoppedValue_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/OptionalStoppingExpectation.lean)
-/
@[path]
private lemma expected_stoppedValue_le
  {m0 : MeasurableSpace Ω}
  {μ : Measure Ω}
  {𝒢 : Filtration ℕ m0} [SigmaFiniteFiltration μ 𝒢]
  {f : ℕ → Ω → ℝ}
  {τ : Ω → ℕ∞}
  {N : ℕ}
-- given
  (h : Supermartingale f 𝒢 μ)
  (hτ : IsStoppingTime 𝒢 τ)
  (hbdd : ∀ ω, τ ω ≤ N) :
-- imply
  μ[stoppedValue f τ] ≤ μ[f 0] := by
-- proof
  have hsub : Submartingale (-f) 𝒢 μ := h.neg
  have h0 : ∀ ω, (fun _ : Ω => (0 : ℕ∞)) ω ≤ τ ω := fun ω => zero_le (a := τ ω)
  have key := main hsub (isStoppingTime_const 𝒢 0) hτ h0 hbdd
  simp only [stoppedValue_const] at key
  have eq1 : μ[stoppedValue (-f) τ] = -μ[stoppedValue f τ] := by
    simp only [integral_neg, stoppedValue, Pi.neg_apply]
  have eq2 : μ[(-f) 0] = -μ[f 0] := integral_neg _
  rw [eq1, eq2] at key
  linarith


-- created on 2026-10-23
-- updated on 2026-12-13
