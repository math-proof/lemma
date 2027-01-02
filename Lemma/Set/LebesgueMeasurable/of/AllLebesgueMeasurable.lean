import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
import Def.Analysis.MeasureTheory.Section_1_2_2
import Abbrev.Prop.SetEuclideanSpace'
open LebesgueMeasurable


/--
[LebesgueMeasurable.finite_union](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_2.lean)
-/
@[path]
private lemma main
  {d n:ℕ}
  {E: Fin n → Set (EuclideanSpace' d)}
-- given
  (hE: ∀ i, LebesgueMeasurable (E i)) :
-- imply
  LebesgueMeasurable (⋃ i, E i) :=
-- proof
  LebesgueMeasurable.finite_union hE


-- created on 2026-10-22
