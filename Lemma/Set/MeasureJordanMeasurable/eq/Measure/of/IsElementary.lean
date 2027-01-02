import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
import Abbrev.SetEuclideanSpace'2
import Abbrev.Prop.SetEuclideanSpace'
open JordanMeasurable


/--
[JordanMeasurable.mes_of_elementary](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_2.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {E: Set (EuclideanSpace' d)}
-- given
  (hE: IsElementary E) :
-- imply
  hE.jordanMeasurable.measure = hE.measure :=
-- proof
  JordanMeasurable.mes_of_elementary hE


-- created on 2026-10-22
