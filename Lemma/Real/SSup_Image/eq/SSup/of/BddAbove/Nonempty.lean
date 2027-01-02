import Syntax.Order.Sup
import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
import Abbrev.SetEuclideanSpace'2
import Abbrev.ExtendedReal.ExtendedReal.SetReal
open EReal


/--
[EReal.sSup_image_coe](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_2.lean)
-/
@[path]
private lemma main
  {S : Set ℝ}
-- given
  (hne : S.Nonempty)
  (hbdd : (sup[z | z ∈ S] z < ∞)) :
-- imply
  sSup ((fun x:ℝ ↦ (x:EReal)) '' S) = ((sSup S : ℝ) : EReal) := by
-- proof
  simp only [Set.image_id'] at *
  exact EReal.sSup_image_coe hne hbdd


-- created on 2026-10-22
