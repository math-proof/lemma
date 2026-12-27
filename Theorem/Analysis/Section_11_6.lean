module
import all Theorem.Analysis.Section_11_5
public import Mathlib
public import Abbrev.Analysis.Section_9_8
public import Abbrev.Analysis.Section_11_5


public section

/-!
# Analysis I, Section 11.6: Riemann integrability of monotone functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Riemann integrability of monotone functions.

-/
namespace Chapter11

open Chapter9 Chapter11.BoundedInterval

private theorem glue_steps {I J K : BoundedInterval} (h : K.joins I J)
    {u v : ℝ → ℝ} (hu : PiecewiseConstantOn u I) (hv : PiecewiseConstantOn v J) :
    ∃ w, PiecewiseConstantOn w K ∧ Set.EqOn w u I ∧ Set.EqOn w v J ∧
      PiecewiseConstantOn.integ w K =
        PiecewiseConstantOn.integ u I + PiecewiseConstantOn.integ v J := by
  classical
  let w := fun x => if x ∈ (I : Set ℝ) then u x else v x
  have hi : Set.EqOn w u I := fun x hx => by simp [w, hx]
  have hj : Set.EqOn w v J := by
    intro x hx
    have hn : x ∉ (I : Set ℝ) := fun hi => Set.eq_empty_iff_forall_notMem.mp h.1 x ⟨hi, hx⟩
    simp [w, hn]
  obtain ⟨hw, he⟩ := join_pc h (hu.congr' fun _ hx => (hi hx).symm)
    (hv.congr' fun _ hx => (hj hx).symm)
  refine ⟨w, hw, hi, hj, ?_⟩
  rw [he, PiecewiseConstantOn.integ_congr (fun _ hx => hi hx),
    PiecewiseConstantOn.integ_congr (fun _ hx => hj hx)]

private theorem step_bounds (n : ℕ) {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Icc a b)) {J : BoundedInterval}
    (hj : J = Icc a b ∨ J = Ioc a b) :
    ∃ l u, PiecewiseConstantOn l J ∧ PiecewiseConstantOn u J ∧
      (∀ x ∈ (J : Set ℝ), l x ≤ f x ∧ f x ≤ u x) ∧
      PiecewiseConstantOn.integ u J - PiecewiseConstantOn.integ l J =
        (f b - f a) * (b - a) / 2 ^ n := by
  induction n generalizing a b J with
  | zero =>
    refine ⟨_, _, (ConstantOn.of_const' (f a) J).piecewiseConstantOn,
      (ConstantOn.of_const' (f b) J).piecewiseConstantOn, ?_, ?_⟩
    · intro x hx
      have h : x ∈ Set.Icc a b := by
        rcases hj with rfl | rfl
        · exact hx
        · exact Set.Ioc_subset_Icc_self hx
      exact ⟨hf (Set.left_mem_Icc.mpr hab) h h.1, hf h (Set.right_mem_Icc.mpr hab) h.2⟩
    · have hl : J.length = b - a := by
        rcases hj with rfl | rfl <;> simp [length, max_eq_left (sub_nonneg.mpr hab)]
      rw [PiecewiseConstantOn.integ_const, PiecewiseConstantOn.integ_const, hl, sub_mul,
        pow_zero, div_one]
  | succ n ih =>
    let c := (a + b) / 2
    have hac : a ≤ c := by unfold c; linarith
    have hcb : c ≤ b := by unfold c; linarith
    obtain ⟨A, ha, hjoin⟩ : ∃ A, (A = Icc a c ∨ A = Ioc a c) ∧ J.joins A (Ioc c b) := by
      rcases hj with rfl | rfl
      · exact ⟨_, Or.inl rfl, join_Icc_Ioc hac hcb⟩
      · exact ⟨_, Or.inr rfl, join_Ioc_Ioc hac hcb⟩
    obtain ⟨l, u, pl, pu, hlu, he⟩ :=
      ih hac (hf.mono (Set.Icc_subset_Icc le_rfl hcb)) ha
    obtain ⟨l', u', pl', pu', hlu', he'⟩ :=
      ih hcb (hf.mono (Set.Icc_subset_Icc hac le_rfl)) (J := Ioc c b) (Or.inr rfl)
    obtain ⟨L, pL, hL, hL', eL⟩ := glue_steps hjoin pl pl'
    obtain ⟨U, pU, hU, hU', eU⟩ := glue_steps hjoin pu pu'
    refine ⟨L, U, pL, pU, ?_, ?_⟩
    · intro x hx
      rw [hjoin.2.1] at hx
      rcases hx with hx | hx
      · rw [hL hx, hU hx]; exact hlu x hx
      · rw [hL' hx, hU' hx]; exact hlu' x hx
    · rw [eL, eU, add_sub_add_comm, he, he']
      unfold c
      ring

/-- Proposition 11.6.1 (i) -/
theorem integ_of_monotone {a b:ℝ} {f:ℝ → ℝ} (hf: MonotoneOn f (Icc a b)) :
  IntegrableOn f (Icc a b) := by
  by_cases hab : a ≤ b
  · have hb : BddOn f (Icc a b) := by
      refine ⟨max |f a| |f b|, fun x hx => ?_⟩
      have hx' : x ∈ Set.Icc a b := hx
      have hl := hf (Set.left_mem_Icc.mpr hab) hx hx'.1
      have hu := hf hx (Set.right_mem_Icc.mpr hab) hx'.2
      exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hl),
        hu.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    refine ⟨hb, (lower_integral_le_upper hb).antisymm ?_⟩
    by_contra! h
    have hd := sub_pos.mpr h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      ((f b - f a) * (b - a) / (upper_integral f (Icc a b) - lower_integral f (Icc a b)))
      (by norm_num : (1 : ℝ) < 2)
    obtain ⟨l, u, pl, pu, hl, he⟩ := step_bounds n hab hf (J := Icc a b) (Or.inl rfl)
    have hu := upper_integral_le_integ hb (fun x hx => (hl x hx).2) pu
    have hlo := integ_le_lower_integral hb (fun x hx => (hl x hx).1) pl
    unfold PiecewiseConstantOn.integ' at hu hlo
    have hgap := sub_le_sub hu hlo
    rw [he, le_div_iff₀ (by positivity)] at hgap
    exact (not_lt_of_ge hgap) (by simpa [mul_comm] using (div_lt_iff₀ hd).mp hn)
  · exact (integ_on_subsingleton (by simp [length, max_eq_right (sub_nonpos.mpr (le_of_not_ge hab))])).1

/-- Proposition 11.6.1 (ii) -/
theorem integ_of_antitone {a b:ℝ} {f:ℝ → ℝ} (hf: AntitoneOn f (Icc a b)) :
  IntegrableOn f (Icc a b) := by
  rw [←neg_neg f]; apply (integ_of_monotone _).neg.1; convert hf.neg using 1

end Chapter11
