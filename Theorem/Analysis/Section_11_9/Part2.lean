module
public import Mathlib
public import Mathlib.Topology.ContinuousOn
public import Theorem.Analysis.Section_7_3
public import Theorem.Analysis.Section_9_4.Part2
public import Abbrev.Analysis.Section_9_8
public import Theorem.Analysis.Section_10_1.Part2
public import Abbrev.Analysis.Section_10_2
public import Theorem.Analysis.Section_11_6
public import Mathlib.Topology.Instances.Irrational
public import Theorem.Analysis.Section_11_8.Part6
public import Abbrev.Chapter11.Real.FunctionRealS.BoundedInterval.FunctionRealS
public import Abbrev.Chapter11.Prop.FunctionRealS.BoundedInterval.FunctionRealS
public import Abbrev.Analysis.Section_11_9


public section

/-!
# Analysis I, Section 11.9: The two fundamental theorems of calculus

I have attempted to make the translation as faithful a paraphrasing as possible of the
original text. When there is a choice between a more idiomatic Lean solution and a
more faithful translation, I have generally chosen the latter. In particular, there will
be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I
have consciously avoided doing so.

Main constructions and results of this section:
- The fundamental theorems of calculus.
-/
namespace Chapter11

open Chapter9 Chapter10 Chapter11.BoundedInterval

open scoped Topology

theorem deriv_of_integ {a b : ℝ} (_hab : a < b) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) (hcts : ContinuousWithinAt f (Icc a b) x) :
    HasDerivWithinAt (fun y => integ f (Icc a y)) (f x) (.Icc a b) x := by
  apply HasDerivWithinAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp hcts ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hy hdist
  change y ∈ Set.Icc a b at hy
  change dist y x < δ at hdist
  rw [Real.dist_eq, abs_lt] at hdist
  have bounds {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
      (hl : -δ < u - x) (hr : v - x < δ) :
      (f x - ε) * (v - u) ≤ integ f (Icc a v) - integ f (Icc a u) ∧
      integ f (Icc a v) - integ f (Icc a u) ≤ (f x + ε) * (v - u) := by
    have H := ((hf.join (join_Icc_Ioc (hu.trans huv) hv)).1.join (join_Icc_Ioc hu huv)).2
    have near (z : ℝ) (hz : z ∈ (Ioc u v : BoundedInterval)) : |f z - f x| < ε := by
      change u < z ∧ z ≤ v at hz
      rw [← Real.dist_eq]
      apply hc
      · exact ⟨hu.trans hz.1.le, hz.2.trans hv⟩
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have h₁ := (IntegrableOn.const (f x - ε) _).1.mono H.1
      (fun z hz => by linarith [(abs_lt.mp (near z hz)).1])
    have h₂ := H.1.mono (IntegrableOn.const (f x + ε) _).1
      (fun z hz => by linarith [(abs_lt.mp (near z hz)).2])
    rw [H.2, add_sub_cancel_left]
    simpa [IntegrableOn.const, huv] using And.intro h₁ h₂
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_le]
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have H := bounds hx.1 h hy.2 (by linarith) hdist.2
    constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have H := bounds hy.1 h hx.2 hdist.1 (by linarith)
    constructor <;> linarith

private theorem continuousAtSeries {x : ℝ} (hx : ¬ ∃ r : ℚ, x = r) :
    ContinuousAt f_9_8_5 x := by
  have hs : Summable g_9_8_5 := by
    rw [← q_9_8_5.summable_iff]
    simpa [Function.comp_def, g_9_8_5, zpow_neg, inv_pow] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  let F (y : ℝ) := {r : ℚ | (r : ℝ) < y}.indicator g_9_8_5
  have he : f_9_8_5 = fun y => ∑' r, F y r :=
    funext fun y => tsum_subtype {r : ℚ | (r : ℝ) < y} g_9_8_5
  rw [he]
  apply tendsto_tsum_of_dominated_convergence (f := F) (g := F x) hs
  · intro r
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne (show x ≠ (r : ℝ) from fun h => hx ⟨r, h⟩) with h | h
    · filter_upwards [gt_mem_nhds h] with y hy
      simp [F, not_lt.mpr h.le, not_lt.mpr hy.le]
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [F, h, hy]
  · filter_upwards with y r
    have h : 0 ≤ g_9_8_5 r := by unfold g_9_8_5; positivity
    simp only [F, Set.indicator, Real.norm_eq_abs]
    split <;> simp only [abs_of_nonneg h, le_refl, abs_zero, h]

theorem ContinuousOn.of_F_11_9_2 : ContinuousOn F_11_9_2 (.Icc 0 1) := cts_of_integ IntegrableOn.of_f_9_8_5

theorem DifferentiableOn.of_F_11_9_2 {x:ℝ} (hx: ¬ ∃ r:ℚ, x = r) (hx': x ∈ Set.Icc 0 1) :
  DifferentiableWithinAt ℝ F_11_9_2 (.Icc 0 1) x := by
  have := deriv_of_integ (show 0 < 1 by norm_num) .of_f_9_8_5 hx' (continuousAtSeries hx).continuousWithinAt
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt] at this
  exact ⟨_, this⟩

end Chapter11
