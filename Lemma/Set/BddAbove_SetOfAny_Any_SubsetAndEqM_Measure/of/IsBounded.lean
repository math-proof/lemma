import Mathlib
import Syntax.Order.Sup
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
import Abbrev.SetEuclideanSpace'2
import Abbrev.Prop.SetEuclideanSpace'
import Abbrev.ExtendedReal.ExtendedReal.SetReal


/--
[Jordan_inner_bddAbove](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_2.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {E: Set (EuclideanSpace' d)}
-- given
  (hE: Bornology.IsBounded E) :
-- imply
  sup[m : ℝ | ∃ (A : Set (EuclideanSpace' d)), ∃ hA : IsElementary A,
        A ⊆ E ∧ m = hA.measure] m < ∞ := by
-- proof
  simpa only [Set.image_id'] using Jordan_inner_bddAbove hE


-- created on 2026-10-22
