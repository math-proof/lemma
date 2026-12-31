module
import all Theorem.Analysis.Section_8_2.Part2
public import Mathlib
public import Mathlib.Algebra.Field.Power
public import Theorem.Analysis.Section_7_2.Part7
public import Abbrev.Series.Series.Int
public import Theorem.Analysis.Section_7_3
public import Abbrev.Analysis.Section_7_4
public import Theorem.Analysis.Section_8_1.Part4
public import Theorem.Analysis.Section_8_2.Part3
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

open Chapter7 Chapter7.Series _root_.Finset Function Filter

/-- Not in textbook, but should have been included (the series laws are significantly harder
to establish without this) -/
theorem Sum'.of_finsupp {X:Type} {f:X → ℝ} {A: Finset X} (h: ∀ x ∉ A, f x = 0) : Sum' f = ∑ x ∈ A, f x := by
  unfold Sum'
  set E := { x | f x ≠ 0 }
  have hE : E ⊆ A := by intro _; simp [E]; grind
  have hfin : Finite E := Finite.Set.subset _ hE
  set E' := E.toFinite.toFinset
  rw [Sum.of_finite (fun x:E ↦ f x), ←E'.sum_subtype (by simp [E'])]
  replace hE : E' ⊆ A := by aesop
  apply sum_subset hE; aesop

/-- Connection with Mathlib's {name}`Summable` property. Some version of this might be suitable
    for Mathlib? -/
theorem AbsConvergent'.iff_Summable {X:Type} (f:X → ℝ) : AbsConvergent' f ↔ Summable f := by
  simp [←summable_abs_iff, AbsConvergent']
  simp [summable_iff_vanishing_norm]
  classical
  constructor
  . intro h ε hε
    set s := Set.range fun A ↦ ∑ x ∈ A, |f x|
    have hnon : s.Nonempty := by simp [s]; use 0, ∅; simp
    have : (sSup s)-ε < sSup s := by linarith
    simp [lt_csSup_iff h hnon,s] at this; choose S hS using this
    use S; intro T hT
    rw [abs_of_nonneg (by positivity)]
    have : ∑ x ∈ T, |f x| + ∑ x ∈ S, |f x| ≤ sSup s := by
      apply le_csSup h
      simp [s]; exact ⟨ T ∪ S, sum_union hT ⟩
    linarith
  intro h; choose S hS using h 1 (by norm_num)
  rw [bddAbove_def]
  use ∑ x ∈ S, |f x| + 1; simp; intro T
  calc
    _ = ∑ x ∈ (T ∩ S), |f x| + ∑ x ∈ (T \ S), |f x| := by
      have hT : (T ∩ S) ∪ (T \ S) = T := by
        ext x; simp; tauto
      simpa [hT] using
        Finset.sum_union (s₁ := T ∩ S) (s₂ := T \ S) (Finset.disjoint_sdiff_inter T S).symm
    _ ≤ _ := by
      gcongr
      . exact inter_subset_right
      apply le_of_lt (lt_of_abs_lt (hS _ disjoint_sdiff_self_left))

/-- Maybe suitable for porting to Mathlib? -/
theorem Filter.Eventually.int_natCast_atTop (p: ℤ → Prop) :
  (∀ᶠ n in .atTop, p n) ↔ ∀ᶠ n:ℕ in .atTop, p ↑n := by
  refine ⟨ Eventually.natCast_atTop, ?_ ⟩
  simp [eventually_atTop]
  intro N hN; use N; intro n hn
  lift n to ℕ using (by omega)
  simp at hn; solve_by_elim

theorem Filter.Tendsto.int_natCast_atTop {R:Type} (f: ℤ → R) (l: Filter R) :
atTop.Tendsto f l ↔ atTop.Tendsto (f ∘ Nat.cast) l := by
  simp [tendsto_iff_eventually]
  peel with p h
  simp [←eventually_atTop]
  convert Eventually.int_natCast_atTop _

/-- Connection with Mathlib's {name}`tsum` (or {kw (of := «termΣ'_,_»)}`Σ'`) operation -/
theorem Sum'.eq_tsum {X:Type} (f:X → ℝ) (h: AbsConvergent' f) :
  Sum' f = ∑' x, f x := by
  set E := {x | f x ≠ 0}
  have hs := (AbsConvergent'.iff_Summable f).mp h
  have hc : Countable E := hs.countable_support.to_subtype
  rcases finite_or_infinite E with hfin | hinf
  · rw [of_finsupp (A := E.toFinite.toFinset)]
    · exact (tsum_eq_sum (s := E.toFinite.toFinset) (by simp [E])).symm
    · simp [E]
  have hE := (CountablyInfinite.iff' E).mpr ⟨hc, hinf⟩
  have hsub := (AbsConvergent'.of_countable hE).mp (h.subtype E)
  exact hsub.hasSum.tsum_eq.symm.trans (tsum_subtype_eq_of_support_subset (fun x hx => hx))

/-- Not in textbook, but should have been included (the series laws are significantly harder
to establish without this) -/
theorem Sum'.of_countable_supp {X:Type} {f:X → ℝ} {A: Set X} (hA: CountablyInfinite A)
  (hfA : ∀ x ∉ A, f x = 0) (hconv: AbsConvergent' f):
  AbsConvergent' (fun x:A ↦ f x) ∧ Sum' f = Sum (fun x:A ↦ f x) := by
  have hsub := hconv.subtype A
  have hs := ((AbsConvergent'.of_countable hA).mp hsub).hasSum
  refine ⟨hsub, (eq_tsum f hconv).trans ?_⟩
  have hsupport : Function.support f ⊆ A := fun x hx => by
    by_contra h
    exact hx (hfA x h)
  exact (tsum_subtype_eq_of_support_subset hsupport).symm.trans hs.tsum_eq

/-- This law is not explicitly stated in Proposition 8.2.6, but follows easily from parts (a) and (b). -/
theorem Sum'.sub {X:Type} {f g:X → ℝ} (hf: AbsConvergent' f) (hg: AbsConvergent' g) :
  AbsConvergent' (f-g) ∧ Sum' (f - g) = Sum' f - Sum' g := by
  have hs := (AbsConvergent'.iff_Summable f).mp hf
  have ht := (AbsConvergent'.iff_Summable g).mp hg
  have hsub := (AbsConvergent'.iff_Summable (f - g)).mpr (hs.sub ht)
  refine ⟨hsub, ?_⟩
  rw [eq_tsum _ hsub, eq_tsum _ hf, eq_tsum _ hg]
  exact hs.tsum_sub ht

end Chapter8
