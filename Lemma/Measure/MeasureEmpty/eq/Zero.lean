import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Abbrev.Prop.SetEuclideanSpace'
open BoundedInterval
open Pointwise
open IsElementary


/--
[IsElementary.measure_of_empty](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_1.lean)
-/
@[path]
private lemma main
  {d:ℕ} :
-- imply
  (IsElementary.empty d).measure = 0 :=
-- proof
  IsElementary.measure_of_empty d


-- created on 2026-10-22
