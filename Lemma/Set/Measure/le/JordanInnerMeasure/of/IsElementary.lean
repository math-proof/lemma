import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
import Abbrev.SetEuclideanSpace'2
import Abbrev.Prop.SetEuclideanSpace'


/--
[le_Jordan_inner_self](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_2.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {A: Set (EuclideanSpace' d)}
-- given
  (hA: IsElementary A) :
-- imply
  hA.measure ≤ Jordan_inner_measure A :=
-- proof
  le_Jordan_inner_self hA


-- created on 2026-10-22
