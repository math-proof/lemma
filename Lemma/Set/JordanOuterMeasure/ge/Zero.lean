import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
import Abbrev.SetEuclideanSpace'2


/--
[Jordan_outer_measure_nonneg](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_2.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {E: Set (EuclideanSpace' d)} :
-- imply
  0 ≤ Jordan_outer_measure E :=
-- proof
  Jordan_outer_measure_nonneg E


-- created on 2026-10-22
