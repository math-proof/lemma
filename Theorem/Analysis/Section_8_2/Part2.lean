module
public import Mathlib
public import Mathlib.Algebra.Field.Power
public import Theorem.Analysis.Section_7_2.Part7
public import Abbrev.Series.Series.Int
public import Theorem.Analysis.Section_7_3
public import Abbrev.Analysis.Section_7_4
public import Theorem.Analysis.Section_8_1.Part4
public import Abbrev.Chapter8.Real.Function_Real


public section

/-!
# Analysis I, Section 8.2: Summation on infinite sets

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Absolute convergence and summation on countably infinite or general sets.
- Connections with Mathlib's {name}`Summable` and {name}`tsum`.
- The Riemann rearrangement theorem.

Some non-trivial API is provided beyond what is given in the textbook in order connect these
notions with existing summation notions.

After this section, the summation notation developed here will be deprecated in favor of Mathlib's API for {name}`Summable` and {name}`tsum`.

-/
namespace Chapter8

open Chapter7 Chapter7.Series Finset Function Filter

theorem Sum.of_finite {X:Type} [hX:Finite X] (f:X → ℝ) : Sum f = ∑ x ∈ @Finset.univ X (Fintype.ofFinite X), f x := by
  have : ¬ AbsConvergent f := by
    by_contra!; choose g hg _ using this
    rw [←hg.finite_iff, ←not_infinite_iff_finite] at hX; apply hX; infer_instance
  simp [Sum, this, hX]

theorem AbsConvergent.comp {X: Type} {f:X → ℝ} {g:ℕ → X} (h: Bijective g) (hf: AbsConvergent f) : (f ∘ g:Series).absConverges := by
  choose g' hbij hconv using hf
  choose g'_inv hleft hright using bijective_iff_has_inverse.mp hbij
  have hG : Bijective (g'_inv ∘ g) := .comp ⟨hright.injective, hleft.surjective⟩ h
  have hfun : (fun n ↦ (f ∘ g') ((g'_inv ∘ g) n)) = f ∘ g := by
    ext n; simp [hright (g n)]
  rw [← hfun]
  exact (absConverges_of_permute hconv hG).1

theorem Sum.eq {X: Type} {f:X → ℝ} {g:ℕ → X} (h: Bijective g) (hfg: (f ∘ g:Series).absConverges) : (f ∘ g:Series).convergesTo (Sum f) := by
  have : AbsConvergent f := .mk h hfg
  unfold Sum
  rw [dif_pos this]
  choose hbij hconv using this.choose_spec
  set g' := this.choose
  choose g'_inv hleft hright using bijective_iff_has_inverse.mp hbij
  have hG : Bijective (g'_inv ∘ g) := .comp ⟨hright.injective, hleft.surjective⟩ h
  have hfun : (fun n ↦ (f ∘ g') ((g'_inv ∘ g) n)) = f ∘ g := by
    ext n; simp [hright (g n)]
  have hperm := absConverges_of_permute hconv hG
  rw [hfun] at hperm
  rw [hperm.2]
  exact convergesTo_sum ⟨_, (nat_convergesTo_iff (f ∘ g) _).mpr
    ((nat_absConverges_iff _).mp hfg).hasSum.tendsto_sum_nat⟩

theorem Sum.of_comp {X Y:Type} {f:X → ℝ} (h: AbsConvergent f) {g: Y → X} (hbij: Bijective g) : AbsConvergent (f ∘ g) ∧ Sum f = Sum (f ∘ g) := by
  choose g' hbij' hconv' using h
  choose g_inv hleft hright using bijective_iff_has_inverse.mp hbij
  have hbij_g_inv_g' : Bijective (g_inv ∘ g') := .comp ⟨hright.injective, hleft.surjective⟩ hbij'
  have hident : (f ∘ g) ∘ g_inv ∘ g' = f ∘ g' := by ext n; simp [hright (g' n)]
  have hconv_fg : (((f ∘ g) ∘ g_inv ∘ g') : Series).absConverges := by
    rw [hident]
    exact hconv'
  refine ⟨ ⟨ g_inv ∘ g', ⟨ hbij_g_inv_g', hconv_fg ⟩ ⟩, ?_ ⟩
  have h := eq (f := f ∘ g) hbij_g_inv_g' hconv_fg
  rw [hident] at h
  solve_by_elim [convergesTo_uniq, eq]

@[simp]
theorem Finset.Icc_eq_cast (N:ℕ) : Icc 0 (N:ℤ) = map Nat.castEmbedding (.Icc 0 N) := by
  ext n; simp; constructor
  . intro ⟨ hn, _ ⟩; lift n to ℕ using hn; use n; simp_all
  rintro ⟨ _, ⟨ _, rfl ⟩ ⟩; simp_all

theorem Finset.Icc_empty {N:ℤ} (h: ¬ N ≥ 0) : Icc 0 N = ∅ := by
  ext; simp; intros; contrapose! h; linarith

private theorem AbsConvergent.hasSum {X : Type} {f : X → ℝ} (hf : AbsConvergent f) :
    HasSum f (Sum f) := by
  obtain ⟨g, hg, hfg⟩ := hf
  let e := Equiv.ofBijective g hg
  have hs := (nat_absConverges_iff (f ∘ g)).mp hfg
  have ht := (nat_convergesTo_iff (f ∘ g) (Sum f)).mp (Sum.eq (f := f) hg hfg)
  have heq : Sum f = ∑' n, (f ∘ g) n := tendsto_nhds_unique ht hs.hasSum.tendsto_sum_nat
  rw [heq]
  exact e.hasSum_iff.mp hs.hasSum

private theorem nat_hasSum_series_sum {a : ℕ → ℝ} (h : Summable a) :
    HasSum a (a : Series).sum := by
  have heq := sum_of_converges ((nat_convergesTo_iff a (∑' i, a i)).mpr h.hasSum.tendsto_sum_nat)
  rw [heq]
  exact h.hasSum

theorem sum_of_sum_of_AbsConvergent {f : ℕ × ℕ → ℝ} (hf : AbsConvergent f) :
    (∀ n, ((fun m ↦ f (n, m)) : Series).absConverges) ∧
      ((fun n ↦ ((fun m ↦ f (n, m)) : Series).sum) : Series).convergesTo (Sum f) := by
  have hs := hf.hasSum
  have hrow := hs.summable.prod_factor
  constructor
  · intro n
    exact (nat_absConverges_iff (fun m => f (n, m))).mpr (hrow n)
  · let b := fun n => ((fun m => f (n, m)) : Series).sum
    have h : HasSum b (Sum f) := hs.prod_fiberwise (g := b) fun n =>
      nat_hasSum_series_sum (hrow n)
    exact (nat_convergesTo_iff b (Sum f)).mpr h.tendsto_sum_nat

/-- Theorem 8.2.2, third version -/
theorem sum_of_sum_of_AbsConvergent' {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) :
  (∀ m, ((fun n ↦ f (n, m)):Series).absConverges) ∧
  (fun m ↦ ((fun n ↦ f (n, m)):Series).sum:Series).convergesTo (Sum f) := by
  set π: ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.1)
  have hπ: Bijective π := Involutive.bijective (congrFun rfl)
  have hfg := Sum.of_comp hf hπ
  have hsum := sum_of_sum_of_AbsConvergent hfg.1
  refine ⟨?_, ?_⟩
  · intro m
    exact hsum.1 m
  · rw [hfg.2]
    exact hsum.2

/-- Theorem 8.2.2, fourth version -/
theorem sum_comm {f:ℕ × ℕ → ℝ} (hf:AbsConvergent f) :
  (fun n ↦ ((fun m ↦ f (n, m)):Series).sum:Series).sum = (fun m ↦ ((fun n ↦ f (n, m)):Series).sum:Series).sum := by
  simp [sum_of_converges (sum_of_sum_of_AbsConvergent hf).2,
        sum_of_converges (sum_of_sum_of_AbsConvergent' hf).2]

end Chapter8
