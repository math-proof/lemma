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

open Chapter9 Chapter10 BoundedInterval

theorem IntegrableOn.mono {I : BoundedInterval} {f g : ℝ → ℝ}
    (hf : IntegrableOn f I) (hg : IntegrableOn g I) (h : MajorizesOn g f I) :
    integ f I ≤ integ g I := by
  by_contra! hlt
  obtain ⟨p, hp, hpc, hpi⟩ := lt_of_gt_upper_integral hg.1 hlt
  exact hpi.not_ge (upper_integral_le_integ hf.1 (g := p)
    (fun x hx => (h x hx).trans (hp x hx)) hpc)

/-- Theorem 11.4.1 (h) (Laws of integration) / Exercise 11.4.1 -/
theorem IntegrableOn.join {I J K: BoundedInterval} (hIJK: K.joins I J)
  {f: ℝ → ℝ} (h: IntegrableOn f K) :
  IntegrableOn f I ∧ IntegrableOn f J ∧ integ f K = integ f I + integ f J := by
  sorry

/-- Theorem 11.9.1 (First Fundamental Theorem of Calculus). -/
theorem cts_of_integ {a b:ℝ} {f:ℝ → ℝ} (hf: IntegrableOn f (Icc a b)) :
  ContinuousOn (fun x => integ f (Icc a x)) (.Icc a b) := by
  -- This proof is written to follow the structure of the original text.
  set F : ℝ → ℝ := fun x => integ f (Icc a x)
  choose M hM using hf.1
  have {x y:ℝ} (hxy: x < y) (hx: x ∈ Set.Icc a b) (hy: y ∈ Set.Icc a b) : |F y - F x| ≤ M * (y - x) := by
    simp at hx hy
    have := ((hf.join (join_Icc_Ioc hy.1 hy.2)).1.join (join_Icc_Ioc hx.1 (le_of_lt hxy))).2
    simp [F, this.2, abs_le']
    constructor
    . convert this.1.mono (g := fun _ ↦ M) (IntegrableOn.const _ _).1 _
      . simp [IntegrableOn.const, le_of_lt hxy]
      intro z hz
      specialize hM z ?_
      . simp at *; grind
      grind [abs_le']
    rw [neg_le]
    convert (IntegrableOn.const _ _).1.mono (f := fun _ ↦ -M) this.1 _
    . simp [IntegrableOn.const, le_of_lt hxy]
    intro z hz
    specialize hM z ?_
    . simp at *; grind
    grind [abs_le']
  replace {x y:ℝ} (hx: x ∈ Set.Icc a b) (hy: y ∈ Set.Icc a b) :
    |F y - F x| ≤ M * |x-y| := by
    obtain h | rfl | h := lt_trichotomy x y
    . simp [abs_of_neg (show x-y < 0 by linarith), this h hx hy]
    . simp
    . simp [abs_of_pos (show 0 < x-y by linarith), abs_sub_comm, this h hy hx]
  replace : UniformContinuousOn F (.Icc a b) := by
    simp [Metric.uniformContinuousOn_iff, Real.dist_eq, -Set.mem_Icc]
    intro ε hε
    use (ε/(max M 1)), (by positivity)
    intro x hx y hy hxy
    calc
      _ = |F y - F x| := by rw [abs_sub_comm]
      _ ≤ M * |x-y| := this hx hy
      _ ≤ (max M 1) * |x-y| := by gcongr; apply le_max_left
      _ < (max M 1) * (ε / (max M 1)) := by gcongr
      _ = _ := by field_simp
  exact this.continuousOn

/-- Example 11.9.2 -/
theorem IntegrableOn.of_f_9_8_5 : IntegrableOn f_9_8_5 (Icc 0 1) := by
  apply integ_of_monotone
  intro x _ y _ hxy
  have hs : Summable g_9_8_5 := by
    rw [← q_9_8_5.summable_iff]
    simpa [Function.comp_def, g_9_8_5, zpow_neg, inv_pow] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  let i : {r : ℚ // (r : ℝ) < x} → {r : ℚ // (r : ℝ) < y} :=
    fun r => ⟨r.1, r.2.trans_le hxy⟩
  exact (hs.subtype _).tsum_le_tsum_of_inj i
    (fun _ _ h => Subtype.ext (congrArg (fun r : {r : ℚ // (r : ℝ) < y} => r.val) h))
    (fun _ _ => by unfold g_9_8_5; positivity) (fun _ => le_rfl) (hs.subtype _)

end Chapter11
