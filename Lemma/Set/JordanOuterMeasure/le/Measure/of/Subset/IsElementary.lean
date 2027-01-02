import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
import Abbrev.SetEuclideanSpace'2
import Abbrev.Prop.SetEuclideanSpace'


/--
[Jordan_outer_le](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_2.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {E A: Set (EuclideanSpace' d)}
-- given
  (hA: IsElementary A)
  (hAE: E ⊆ A) :
-- imply
  Jordan_outer_measure E ≤ hA.measure :=
-- proof
  Jordan_outer_le hA hAE


-- created on 2026-10-22
