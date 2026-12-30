import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
open BoundedInterval Lebesgue_outer_measure


/--
[le_of_finset_cover](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_1.lean)
-/
@[path]
private lemma main
  [NeZero (d : ℕ)]
  {E : Set (EuclideanSpace' d)}
  {I : ℕ → Finset (Box d)}
-- given
  (h₀ : E ⊆ ⋃ n, ⋃ B ∈ I n, B.toSet) :
-- imply
  Lebesgue_outer_measure E ≤ ∑' n, (∑ B ∈ I n, B.volume).toEReal :=
-- proof
  Lebesgue_outer_measure.le_of_finset_cover (Nat.pos_of_neZero (n := d)) E I h₀


-- created on 2026-10-22
-- updated on 2026-12-30
