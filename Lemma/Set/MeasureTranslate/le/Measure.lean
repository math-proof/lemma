import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
import Abbrev.SetEuclideanSpace'2
open Pointwise
open JordanMeasurable


/--
[JordanMeasurable.measure_of_translate](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_2.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {E: Set (EuclideanSpace' d)}
  {x: EuclideanSpace' d}
-- given
  (hE: JordanMeasurable E) :
-- imply
  (hE.translate x).measure ≤ hE.measure :=
-- proof
  JordanMeasurable.measure_of_translate hE x


-- created on 2026-10-22
