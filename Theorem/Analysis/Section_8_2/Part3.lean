module
import all Theorem.Analysis.Section_8_2.Part2
public import Mathlib
public import Mathlib.Algebra.Field.Power
public import Theorem.Analysis.Section_7_2.Part7
public import Abbrev.Series.Series.Int
public import Theorem.Analysis.Section_7_3
public import Abbrev.Analysis.Section_7_4
public import Theorem.Analysis.Section_8_1.Part4
public import Theorem.Analysis.Section_8_2.Part2
public import Abbrev.Chapter8.Prop.Function_Real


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

theorem AbsConvergent'.of_finite {X:Type} [Finite X] (f:X → ℝ) : AbsConvergent' f := by
  have _ := Fintype.ofFinite X
  simp [bddAbove_def]; use ∑ x, |f x|; intro A; apply Finset.sum_le_univ_sum_of_nonneg; simp

/-- Not in textbook, but should have been included. -/
theorem AbsConvergent'.of_countable {X:Type} (hX:CountablyInfinite X) {f:X → ℝ} :
  AbsConvergent' f ↔ AbsConvergent f := by
  constructor
  · rintro ⟨L, hL⟩
    have hs : Summable (fun x => |f x|) :=
      summable_of_sum_le (fun x => abs_nonneg (f x)) fun A => hL ⟨A, Set.mem_univ _, rfl⟩
    obtain ⟨g, hg⟩ := hX.symm
    exact ⟨g, hg, (nat_absConverges_iff _).mpr ((summable_abs_iff.mp hs).comp_injective hg.1)⟩
  · intro hf
    have hs := hf.hasSum.summable.abs
    refine ⟨∑' x, |f x|, ?_⟩
    rintro _ ⟨A, _, rfl⟩
    exact hs.sum_le_tsum A (fun x _ => abs_nonneg (f x))

/-- Compare with Mathlib's {name}`Summable.subtype` -/
theorem AbsConvergent'.subtype {X:Type} {f:X → ℝ} (hf: AbsConvergent' f) (A: Set X) :
  AbsConvergent' (fun x:A ↦ f x) := by
  apply BddAbove.mono _ hf
  intro z hz; simp at *; choose A hA using hz
  use A.map (Embedding.subtype _); simp [hA]

end Chapter8
