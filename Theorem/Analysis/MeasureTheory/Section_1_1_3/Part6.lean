module
public import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
public import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
public import Abbrev.SetEuclideanSpace'2
public import Def.Analysis.MeasureTheory.Section_1_1_3.Part6
public import Abbrev.BoundedInterval.Real
open BoundedInterval MeasureTheory
public section


/-!
# Introduction to Measure Theory, Section 1.1.3: Connections with the Riemann integral

A companion to Section 1.1.3 of the book "An introduction to Measure Theory".

-/


namespace PiecewiseConstantFunction

/-- Helper: The integral of a negated piecewise constant function -/
lemma integral_neg {I: BoundedInterval} (g: PiecewiseConstantFunction I) :
    g.neg.integral = -g.integral := by
  unfold PiecewiseConstantFunction.integral PiecewiseConstantFunction.neg
  rw [← Finset.sum_neg_distrib]
  congr 1
  ext J
  ring

private theorem measurable_interval (I : BoundedInterval) : MeasurableSet I.toSet := by
  cases I <;> simp only [BoundedInterval.toSet] <;> measurability

private theorem integral_spec {I : BoundedInterval} (g : PiecewiseConstantFunction I) :
  IntegrableOn g.f I.toSet ∧ (∫ x in I.toSet, g.f x) = g.integral := by
  let s := fun J : g.T => J.val.toSet
  have cover : I.toSet = ⋃ J, s J := by
    rw [g.cover]
    ext x
    simp [s]
  have hm : ∀ J, MeasurableSet (s J) := fun J => measurable_interval J.val
  have hi : ∀ J, IntegrableOn g.f (s J) := by
    intro J
    have hf : volume (s J) ≠ ⊤ :=
      (Bornology.IsBounded.of_boundedInterval J.val).measure_lt_top.ne
    exact (integrableOn_const (C := g.c J) hf).congr_fun
      (fun x hx => (g.const J x hx).symm) (hm J)
  rw [cover]
  refine ⟨integrableOn_finite_iUnion.mpr hi, ?_⟩
  rw [integral_iUnion_fintype hm (fun i j h => g.disjoint i.property j.property
    (fun he => h (Subtype.ext he))) hi]
  unfold integral
  apply Finset.sum_congr rfl
  intro J _
  rw [setIntegral_congr_fun (g := fun _ => g.c J) (hm J) (g.const J), setIntegral_const,
    smul_eq_mul, mul_comm]
  congr 1
  change volume.real J.val.toSet = J.val.length
  have hreal (x : ℝ) : (ENNReal.ofReal x).toReal = max x 0 := by
    rcases le_total 0 x with h | h
    · rw [ENNReal.toReal_ofReal h, max_eq_left h]
    · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_right h]
  cases J.val <;> simp [Measure.real, BoundedInterval.toSet, BoundedInterval.length,
    BoundedInterval.a, BoundedInterval.b, hreal]

/-- The finite partition integral is monotone on the underlying interval. -/
lemma integral_mono' {I: BoundedInterval}
  (g h: PiecewiseConstantFunction I) (h_pointwise: ∀ x ∈ I.toSet, g.f x ≤ h.f x) :
  g.integral ≤ h.integral := by
  rw [← (integral_spec g).2, ← (integral_spec h).2]
  exact setIntegral_mono_on (integral_spec g).1 (integral_spec h).1
    (measurable_interval I) h_pointwise

/-- Passing to the existential representation preserves the integral. -/
lemma to_PiecewiseConstantOn {I: BoundedInterval} (g: PiecewiseConstantFunction I) :
  ∃ (h: PiecewiseConstantOn g.f I), h.integral = g.integral := by
  have h : PiecewiseConstantOn g.f I := ⟨g, fun _ _ => rfl⟩
  refine ⟨h, ?_⟩
  change h.choose.integral = g.integral
  rw [← (integral_spec h.choose).2, ← (integral_spec g).2]
  exact setIntegral_congr_fun (measurable_interval I) h.choose_spec.symm

end PiecewiseConstantFunction

/-- Helper: The lower Darboux set is bounded above -/
lemma LowerDarbouxIntegral.bddAbove {f:ℝ → ℝ} {I: BoundedInterval} (M: ℝ) (hM: ∀ x ∈ I, |f x| ≤ M) :
    BddAbove ({ R | ∃ g: PiecewiseConstantFunction I, g.integral = R ∧ ∀ x ∈ I.toSet, g.f x ≤ f x } : Set ℝ) := by
  rw [bddAbove_def]
  use M * |I|ₗ
  intro R hR
  obtain ⟨g, rfl, hg_lower⟩ := hR
  let g_const := PiecewiseConstantFunction.mkConst I M
  have h_pointwise : ∀ x ∈ I.toSet, g.f x ≤ g_const.f x := by
    intro x hx
    have h_abs : |f x| ≤ M := hM x hx
    rw [abs_le] at h_abs
    simp [g_const, PiecewiseConstantFunction.mkConst]
    have h_g_f : g.f x ≤ f x := hg_lower x hx
    have h_f_M : f x ≤ M := h_abs.2
    linarith
  have h_mono := PiecewiseConstantFunction.integral_mono' g g_const h_pointwise
  rw [PiecewiseConstantFunction.integral_mkConst] at h_mono
  exact h_mono

/-- Helper: The upper Darboux set is bounded below -/
lemma UpperDarbouxIntegral.bddBelow {f:ℝ → ℝ} {I: BoundedInterval} (M: ℝ) (hM: ∀ x ∈ I, |f x| ≤ M) :
    BddBelow ({ R | ∃ h: PiecewiseConstantFunction I, h.integral = R ∧ ∀ x ∈ I.toSet, f x ≤ h.f x } : Set ℝ) := by
  rw [bddBelow_def]
  use -M * |I|ₗ
  intro R hR
  obtain ⟨h, rfl, hh_upper⟩ := hR
  let h_const := PiecewiseConstantFunction.mkConst I (-M)
  have h_pointwise : ∀ x ∈ I.toSet, h_const.f x ≤ h.f x := by
    intro x hx
    have h_abs : |f x| ≤ M := hM x hx
    rw [abs_le] at h_abs
    simp [h_const, PiecewiseConstantFunction.mkConst]
    have h_ineq : f x ≤ h.f x := hh_upper x hx
    calc -M ≤ f x := h_abs.1
      _ ≤ h.f x := h_ineq
  have h_mono := PiecewiseConstantFunction.integral_mono' h_const h h_pointwise
  rw [PiecewiseConstantFunction.integral_mkConst] at h_mono
  exact h_mono

/-- Definition 1.1.6 (Darboux integral, lower is at most upper) -/
-- For any bounded function, the lower Darboux integral is at most the upper Darboux integral.
lemma lower_darboux_le_upper_darboux {f:ℝ → ℝ} {I: BoundedInterval} (hbound: ∃ M, ∀ x ∈ I, |f x| ≤ M) : LowerDarbouxIntegral f I ≤ UpperDarbouxIntegral f I := by
  obtain ⟨M, hM⟩ := hbound
  unfold LowerDarbouxIntegral UpperDarbouxIntegral
  apply csSup_le
  · -- Show lower set is nonempty
    let g_const := PiecewiseConstantFunction.mkConst I (-M)
    use g_const.integral, g_const, rfl
    intro x hx
    have h_abs : |f x| ≤ M := hM x hx
    rw [abs_le] at h_abs
    simp [g_const, PiecewiseConstantFunction.mkConst]
    linarith [h_abs.1]
  · -- Show every lower element ≤ UpperDarbouxIntegral
    intro R hR
    obtain ⟨g, rfl, hg_lower⟩ := hR
    apply le_csInf
    · -- Show upper set is nonempty
      let h_const := PiecewiseConstantFunction.mkConst I M
      use h_const.integral, h_const, rfl
      intro x hx
      have h_abs : |f x| ≤ M := hM x hx
      rw [abs_le] at h_abs
      simp [h_const, PiecewiseConstantFunction.mkConst]
      linarith [h_abs.2]
    · -- Show g.integral is a lower bound for upper set
      intro b hb
      obtain ⟨h, rfl, hh_upper⟩ := hb
      have h_pointwise : ∀ x ∈ I.toSet, g.f x ≤ h.f x := by
        intro x hx
        have hg : g.f x ≤ f x := hg_lower x hx
        have hh : f x ≤ h.f x := hh_upper x hx
        linarith
      exact PiecewiseConstantFunction.integral_mono' g h h_pointwise

