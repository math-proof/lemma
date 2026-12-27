module
import all Theorem.Analysis.Section_11_2.Part5
public import Mathlib
public import Abbrev.Analysis.Section_9_9
public import Theorem.Analysis.Section_11_4


public section

/-!
# Analysis I, Section 11.5: Riemann integrability of continuous functions

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:
- Riemann integrability of uniformly continuous functions.
- Riemann integrability of bounded continuous functions.

-/
namespace Chapter11

open BoundedInterval

open Chapter9

private theorem join_pc {I J K : BoundedInterval} (h : K.joins I J)
    {g : ℝ → ℝ} (hi : PiecewiseConstantOn g I) (hj : PiecewiseConstantOn g J) :
    PiecewiseConstantOn g K ∧ PiecewiseConstantOn.integ g K =
      PiecewiseConstantOn.integ g I + PiecewiseConstantOn.integ g J := by
  obtain ⟨P, hp⟩ := hi
  obtain ⟨Q, hq⟩ := hj
  have hr : PiecewiseConstantWith g (P.join Q h) := by
    intro L hl
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hp _ hl
    · exact hq _ hl
  refine ⟨⟨_, hr⟩, ?_⟩
  rw [PiecewiseConstantOn.integ_def hr, PiecewiseConstantOn.integ_def hp,
    PiecewiseConstantOn.integ_def hq]
  unfold PiecewiseConstantWith.integ
  rw [Partition.intervals_of_join, ← Finset.sum_union_inter]
  symm
  rw [add_eq_left]
  apply Finset.sum_eq_zero
  intro L hl
  obtain ⟨hlp, hlq⟩ := Finset.mem_inter.mp hl
  have hem : (L : Set ℝ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : x ∈ (I : Set ℝ) ∩ (J : Set ℝ) :=
      ⟨(subset_iff _ _).mp (P.contains L hlp) hx, (subset_iff _ _).mp (Q.contains L hlq) hx⟩
    rw [h.1] at hx'
    exact hx'
  rw [length_of_empty_set hem, mul_zero]

private theorem approximate {I : BoundedInterval} {f : ℝ → ℝ}
    (hf : UniformContinuousOn f I) {ε : ℝ} (he : 0 < ε) :
    ∃ g, PiecewiseConstantOn g I ∧ ∀ x ∈ (I : Set ℝ), |f x - g x| ≤ ε := by
  classical
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff_le.mp hf ε he
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (I.length / δ) (by norm_num : (1 : ℝ) < 2)
  suffices ∀ (m : ℕ) (J : BoundedInterval), (J : Set ℝ) ⊆ I → J.length ≤ 2 ^ m * δ →
      ∃ g, PiecewiseConstantOn g J ∧ ∀ x ∈ (J : Set ℝ), |f x - g x| ≤ ε from
    this n I Set.Subset.rfl ((div_lt_iff₀ hd).mp hn).le
  intro m
  induction m with
  | zero =>
    intro J hJ hl
    simp only [pow_zero, one_mul] at hl
    by_cases h : (J : Set ℝ).Nonempty
    · obtain ⟨y, hy⟩ := h
      refine ⟨_, (ConstantOn.of_const' (f y) J).piecewiseConstantOn, fun x hx => ?_⟩
      rw [← Real.dist_eq]
      exact hu x (hJ hx) y (hJ hy) (by rw [Real.dist_eq]; exact (dist_le_length hx hy).trans hl)
    · exact ⟨_, (ConstantOn.of_const' 0 J).piecewiseConstantOn, fun x hx => (h ⟨x, hx⟩).elim⟩
  | succ m ih =>
    intro J hJ hl
    by_cases hs : J.length ≤ 2 ^ m * δ
    · exact ih J hJ hs
    have hpos : 0 < J.length := lt_trans (by positivity) (lt_of_not_ge hs)
    have split : ∃ A B : BoundedInterval, J.joins A B ∧
        A.length ≤ 2 ^ m * δ ∧ B.length ≤ 2 ^ m * δ := by
      rw [pow_succ] at hl
      cases J
      case' Icc a b => refine ⟨Icc a ((a+b)/2), Ioc ((a+b)/2) b, join_Icc_Ioc ?_ ?_, ?_, ?_⟩
      case' Ico a b => refine ⟨Icc a ((a+b)/2), Ioo ((a+b)/2) b, join_Icc_Ioo ?_ ?_, ?_, ?_⟩
      case' Ioc a b => refine ⟨Ioc a ((a+b)/2), Ioc ((a+b)/2) b, join_Ioc_Ioc ?_ ?_, ?_, ?_⟩
      case' Ioo a b => refine ⟨Ioc a ((a+b)/2), Ioo ((a+b)/2) b, join_Ioc_Ioo ?_ ?_, ?_, ?_⟩
      all_goals simp [length, BoundedInterval.a, BoundedInterval.b, max_le_iff, lt_max_iff] at hl hpos ⊢
      all_goals first | constructor <;> linarith | linarith
    obtain ⟨A, B, hj, ha, hb⟩ := split
    rw [hj.2.1] at hJ
    obtain ⟨u, pu, hu'⟩ := ih A (Set.Subset.trans Set.subset_union_left hJ) ha
    obtain ⟨v, pv, hv⟩ := ih B (Set.Subset.trans Set.subset_union_right hJ) hb
    let g := fun x => if x ∈ (A : Set ℝ) then u x else v x
    have hA : ∀ x ∈ (A : Set ℝ), u x = g x := fun x hx => by simp [g, hx]
    have hB : ∀ x ∈ (B : Set ℝ), v x = g x := by
      intro x hx
      have hn : x ∉ (A : Set ℝ) := fun ha => Set.eq_empty_iff_forall_notMem.mp hj.1 x ⟨ha, hx⟩
      simp [g, hn]
    refine ⟨g, (join_pc hj (pu.congr' hA) (pv.congr' hB)).1, ?_⟩
    intro x hx
    rw [hj.2.1] at hx
    rcases hx with hx | hx
    · rw [← hA x hx]; exact hu' x hx
    · rw [← hB x hx]; exact hv x hx

/-- Corollary 11.5.2 -/
theorem integ_of_cts {a b:ℝ} {f:ℝ → ℝ} (hf: ContinuousOn f (Icc a b)) :
  IntegrableOn f (Icc a b) := by
  have hc : IsCompact (Icc a b : Set ℝ) := isCompact_Icc
  have hb : BddOn f (Icc a b) := by
    obtain ⟨M, hM⟩ := (hc.image_of_continuousOn hf.abs).bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  refine ⟨hb, (lower_integral_le_upper hb).antisymm ?_⟩
  apply sub_nonpos.mp
  apply nonneg_of_le_const_mul_eps (C := 2 * (Icc a b).length)
  intro ε he
  obtain ⟨g, hg, heq⟩ := approximate (I := Icc a b)
    (hc.uniformContinuousOn_of_continuous hf) he
  have hp := (ConstantOn.of_const' ε (Icc a b)).piecewiseConstantOn
  have hu := upper_integral_le_integ hb (g := g + fun _ => ε)
    (fun x hx => by simp only [Pi.add_apply]; linarith [(abs_le.mp (heq x hx)).2]) (hg.add hp)
  have hl := integ_le_lower_integral hb (h := g - fun _ => ε)
    (fun x hx => by simp only [Pi.sub_apply]; linarith [(abs_le.mp (heq x hx)).1]) (hg.sub hp)
  unfold PiecewiseConstantOn.integ' at hu hl
  rw [hg.integ_add hp, PiecewiseConstantOn.integ_const] at hu
  rw [hg.integ_sub hp, PiecewiseConstantOn.integ_const] at hl
  linarith

open PiecewiseConstantOn ConstantOn in
set_option maxHeartbeats 999999 in
/-- Proposition 11.5.3 -/
theorem integ_of_bdd_cts {I: BoundedInterval} {f:ℝ → ℝ} (hbound: BddOn f I)
  (hf: ContinuousOn f I) : IntegrableOn f I := by
  -- This proof is written to follow the structure of the original text.
  by_cases hsing : I.length = 0
  . exact (integ_on_subsingleton hsing).1
  have hI : (I:Set ℝ).Nonempty := by
    by_contra h
    exact hsing (length_of_empty_set (Set.not_nonempty_iff_eq_empty.mp h))
  simp [length] at hsing
  set a := I.a
  set b := I.b
  have lower_le_upper := lower_integral_le_upper hbound
  have ⟨ M, hM ⟩ := hbound
  have hMpos : 0 ≤ M := (abs_nonneg _).trans (hM hI.some hI.some_mem)
  have (ε:ℝ) (hε: ε > 0) : upper_integral f I - lower_integral f I ≤ (4*M+2) * ε := by
    wlog hε' : ε < (b-a)/2
    . specialize this _ _ _ _ _ _ hM _ ((b-a)/3) _ _
        <;> first | assumption | linarith | apply this.trans; gcongr <;> linarith
    set I' := Icc (a+ε) (b-ε)
    set Ileft : BoundedInterval := match I with
    | Icc _ _ => Ico a (a + ε)
    | Ico _ _ => Ico a (a + ε)
    | Ioc _ _ => Ioo a (a + ε)
    | Ioo _ _ => Ioo a (a + ε)
    set Iright : BoundedInterval := match I with
    | Icc _ _ => Ioc (b - ε) b
    | Ico _ _ => Ioo (b - ε) b
    | Ioc _ _ => Ioc (b - ε) b
    | Ioo _ _ => Ioo (b - ε) b
    set Ileft' : BoundedInterval := match I with
    | Icc _ _ => Icc a (b - ε)
    | Ico _ _ => Icc a (b - ε)
    | Ioc _ _ => Ioc a (b - ε)
    | Ioo _ _ => Ioc a (b - ε)
    have Ileftlen : Ileft.length = ε := by cases I <;> simp [Ileft, length, le_of_lt hε]
    have Irightlen : Iright.length = ε := by cases I <;> simp [Iright, length, le_of_lt hε]
    have hjoin1 : Ileft'.joins Ileft I' := by
      cases I
      case Icc _ _ => apply join_Ico_Icc <;> linarith
      case Ico _ _ => apply join_Ico_Icc <;> linarith
      case Ioc _ _ => apply join_Ioo_Icc <;> linarith
      case Ioo _ _ => apply join_Ioo_Icc <;> linarith
    have hjoin2: I.joins Ileft' Iright := by
      cases I
      case Icc _ _ => apply join_Icc_Ioc <;> linarith
      case Ico _ _ => apply join_Icc_Ioo <;> linarith
      case Ioc _ _ => apply join_Ioc_Ioc <;> linarith
      case Ioo _ _ => apply join_Ioc_Ioo <;> linarith
    have hf' : IntegrableOn f I' := by
      apply integ_of_cts $ ContinuousOn.mono hf $ subset_trans _ $ (subset_iff _ _).mp $ Ioo_subset I
      intro _; simp; grind
    choose h hhmin hhconst hhint using lt_of_gt_upper_integral hf'.1 (show upper_integral f I' < integ f I' + ε by linarith [hf'.2])
    classical
    set h' : ℝ → ℝ := fun x ↦ if x ∈ I' then h x else M
    have h'const_left (x:ℝ) (hx: x ∈ Ileft) : h' x = M := by
      replace hjoin1 := Set.eq_empty_iff_forall_notMem.mp hjoin1.1 x
      simp_all [h',mem_iff]
    have h'const_right (x:ℝ) (hx: x ∈ Iright) : h' x = M := by
      replace hjoin2 := Set.eq_empty_iff_forall_notMem.mp hjoin2.1 x
      replace hjoin1 := congrArg (x ∈ ·) hjoin1.2.1
      simp_all [h',mem_iff]
    have hmid : PiecewiseConstantOn h' I' := by
      apply hhconst.congr'; intro x hx; simp [h', show x ∈ I' from hx]
    obtain ⟨hleft, h'integ2⟩ := join_pc hjoin1
      (of_const h'const_left).piecewiseConstantOn hmid
    obtain ⟨h'const, h'integ1⟩ := join_pc hjoin2 hleft
      (of_const h'const_right).piecewiseConstantOn
    have h'maj : MajorizesOn h' f I := by
      intro x _; by_cases hxI': x ∈ I' <;> simp [h', hxI']; solve_by_elim; grind [abs_le']
    have h'maj := upper_integral_le_integ (f := f) ⟨M, hM⟩ h'maj h'const
    unfold PiecewiseConstantOn.integ' at h'maj
    have h'integ3 : PiecewiseConstantOn.integ h' Ileft = M * ε := by
      rw [PiecewiseConstantOn.integ_congr h'const_left, integ_const, Ileftlen]
    have h'integ4 : PiecewiseConstantOn.integ h' Iright = M * ε := by
      rw [PiecewiseConstantOn.integ_congr h'const_right, integ_const, Irightlen]
    have h'integ5 : PiecewiseConstantOn.integ h' I' = PiecewiseConstantOn.integ h I' := by
      apply PiecewiseConstantOn.integ_congr; grind [mem_iff]
    choose g hgmin hgconst hgint using gt_of_lt_lower_integral hf'.1 (show integ f I' - ε < lower_integral f I' by linarith [hf'.2])
    set g' : ℝ → ℝ := fun x ↦ if x ∈ I' then g x else -M
    have g'const_left (x:ℝ) (hx: x ∈ Ileft) : g' x = -M := by
      replace hjoin1 := Set.eq_empty_iff_forall_notMem.mp hjoin1.1 x
      simp_all [g', mem_iff]
    have g'const_right (x:ℝ) (hx: x ∈ Iright) : g' x = -M := by
      replace hjoin2 := Set.eq_empty_iff_forall_notMem.mp hjoin2.1 x
      replace hjoin1 := congrArg (x ∈ ·) hjoin1.2.1
      simp_all [g', mem_iff]
    have gmid : PiecewiseConstantOn g' I' := by
      apply hgconst.congr'; intro x hx; simp [g', show x ∈ I' from hx]
    obtain ⟨gleft, g'integ2⟩ := join_pc hjoin1
      (of_const g'const_left).piecewiseConstantOn gmid
    obtain ⟨g'const, g'integ1⟩ := join_pc hjoin2 gleft
      (of_const g'const_right).piecewiseConstantOn
    have g'maj : MinorizesOn g' f I := by
      intro x _; by_cases hxI': x ∈ I' <;> simp [g', hxI']; solve_by_elim; grind [abs_le']
    have g'maj := integ_le_lower_integral (f := f) ⟨M, hM⟩ g'maj g'const
    unfold PiecewiseConstantOn.integ' at g'maj
    have g'integ3 : PiecewiseConstantOn.integ g' Ileft = -M * ε := by
      rw [PiecewiseConstantOn.integ_congr g'const_left, integ_const, Ileftlen]
    have g'integ4 : PiecewiseConstantOn.integ g' Iright = -M * ε := by
      rw [PiecewiseConstantOn.integ_congr g'const_right, integ_const, Irightlen]
    have g'integ5 : PiecewiseConstantOn.integ g' I' = PiecewiseConstantOn.integ g I' := by
      apply PiecewiseConstantOn.integ_congr; grind [mem_iff]
    have h'join : PiecewiseConstantOn.integ h' I = M * ε + PiecewiseConstantOn.integ h I' + M * ε := by
      rw [h'integ1, h'integ2, h'integ3, h'integ4, h'integ5]
    have g'join : PiecewiseConstantOn.integ g' I = -M * ε + PiecewiseConstantOn.integ g I' + -M * ε := by
      rw [g'integ1, g'integ2, g'integ3, g'integ4, g'integ5]
    linarith [h'maj, g'maj, hhint, hgint, h'join, g'join]
  exact ⟨ hbound, by linarith [nonneg_of_le_const_mul_eps this] ⟩

end Chapter11
