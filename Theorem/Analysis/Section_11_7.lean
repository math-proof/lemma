module
public import Mathlib
public import Mathlib.Topology.Instances.Irrational
public import Theorem.Analysis.Section_11_4
public import Abbrev.Chapter9.FunctionRealS


public section

/-!
# Analysis I, Section 11.7: A non-Riemann integrable function

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- An example of a bounded function on a compact interval that is not Riemann integrable.

-/
namespace Chapter11

open BoundedInterval Chapter9

/-- Proposition 11.7.1 -/
theorem not_integrable : BddOn f_9_3_21 (Icc 0 1) ∧ ¬ IntegrableOn f_9_3_21 (Icc 0 1) := by
  -- This proof is adapted from the structure of the original text.
  have hbdd: BddOn f_9_3_21 (Icc 0 1):= by
    use 1; intro x _; by_cases h: ∃ y:ℚ, y = x <;> simp [f_9_3_21, h]
  refine ⟨ hbdd, ?_ ⟩
  -- On every nondegenerate interval the function takes both values.
  have hinterior (J : BoundedInterval) (hJ : J.length ≠ 0) : J.a < J.b := by
    by_contra! h
    exact hJ (max_eq_right (sub_nonpos.mpr h))
  have hupper : 1 ≤ upper_integral f_9_3_21 (Icc 0 1) := by
    apply le_csInf (integral_bound_upper_nonempty hbdd)
    rintro _ ⟨g, ⟨hmajor, ⟨P, hg⟩⟩, rfl⟩
    dsimp only
    have hc : PiecewiseConstantWith (fun _ => (1 : ℝ)) P :=
      fun _ _ => ConstantOn.of_const' 1 _
    have hone : PiecewiseConstantOn.integ (fun _ => 1) (Icc 0 1) = 1 := by
      rw [PiecewiseConstantOn.integ_const]
      norm_num [BoundedInterval.length, BoundedInterval.a, BoundedInterval.b]
    apply hone.ge.trans
    rw [PiecewiseConstantOn.integ_def hc, PiecewiseConstantOn.integ_def hg]
    apply Finset.sum_le_sum
    intro J hJ
    by_cases hz : J.length = 0
    · simp [hz]
    obtain ⟨x, ⟨q, rfl⟩, hq⟩ := Dense.exists_between (Rat.denseRange_cast (𝕜 := ℝ)) (hinterior J hz)
    have hx : (q : ℝ) ∈ (J : Set ℝ) := (subset_iff _ _).mp (Ioo_subset J) (by simpa using hq)
    rw [← (hc J hJ).eq hx, ← (hg J hJ).eq hx]
    apply mul_le_mul_of_nonneg_right _ J.length_nonneg
    simpa [f_9_3_21] using hmajor _ ((subset_iff _ _).mp (P.contains J hJ) hx)
  have hlower : lower_integral f_9_3_21 (Icc 0 1) ≤ 0 := by
    apply csSup_le (integral_bound_lower_nonempty hbdd)
    rintro _ ⟨g, ⟨hminor, ⟨P, hg⟩⟩, rfl⟩
    dsimp only
    rw [PiecewiseConstantOn.integ_def hg]
    apply Finset.sum_nonpos
    intro J hJ
    by_cases hz : J.length = 0
    · simp [hz]
    obtain ⟨x, hxirr, hx⟩ := Dense.exists_between dense_irrational (hinterior J hz)
    have hxJ : x ∈ (J : Set ℝ) := (subset_iff _ _).mp (Ioo_subset J) (by simpa using hx)
    rw [← (hg J hJ).eq hxJ]
    apply mul_nonpos_of_nonpos_of_nonneg _ J.length_nonneg
    have hirr : ¬ ∃ q : ℚ, (q : ℝ) = x := hxirr
    simpa [f_9_3_21, hirr] using hminor _ ((subset_iff _ _).mp (P.contains J hJ) hxJ)
  intro h
  rw [← h.2] at hupper
  exact one_pos.not_ge (hupper.trans hlower)

end Chapter11
