import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
import Def.Analysis.MeasureTheory.Section_1_2_2
import Abbrev.Prop.SetEuclideanSpace'
open BoundedInterval
open Lebesgue_measure


/--
[Lebesgue_measure.countable_union](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_2.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {E: ℕ → Set (EuclideanSpace' d)}
-- given
  (hmes: ∀ n, LebesgueMeasurable (E n))
  (hdisj: Set.univ.PairwiseDisjoint E) :
-- imply
  Lebesgue_measure (⋃ n, E n) = ∑' n, Lebesgue_measure (E n) :=
-- proof
  Lebesgue_measure.countable_union hmes hdisj


-- created on 2026-10-22
