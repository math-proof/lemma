import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
import Abbrev.Prop.SetEuclideanSpace'
open BoundedInterval
open Pointwise
open IsElementary


/--
[IsElementary.measure_mono](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_1.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {E F: Set (EuclideanSpace' d)}
-- given
  (hE: IsElementary E)
  (hF: IsElementary F)
  (hcont: E ⊆ F) :
-- imply
  hE.measure ≤ hF.measure :=
-- proof
  IsElementary.measure_mono hE hF hcont


-- created on 2026-10-22
