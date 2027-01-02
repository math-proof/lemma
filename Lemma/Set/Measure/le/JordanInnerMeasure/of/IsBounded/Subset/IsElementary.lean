import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_2.Part2
import Abbrev.Prop.SetEuclideanSpace'.SetEuclideanSpace'
import Abbrev.SetEuclideanSpace'2
import Abbrev.Prop.SetEuclideanSpace'


/--
[le_Jordan_inner](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_2.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {E A: Set (EuclideanSpace' d)}
-- given
  (hA: IsElementary A)
  (hAE: A ⊆ E)
  (hE: Bornology.IsBounded E) :
-- imply
  hA.measure ≤ Jordan_inner_measure E :=
-- proof
  le_Jordan_inner hA hAE hE


-- created on 2026-10-22
