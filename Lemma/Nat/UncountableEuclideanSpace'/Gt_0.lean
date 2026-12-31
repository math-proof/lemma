import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part7
open BoundedInterval EuclideanSpace'


/--
[EuclideanSpace'.uncountable](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_1.lean)
-/
@[path]
private lemma main
  {d:ℕ}
-- given
  (h₀: d > 0) :
-- imply
  Uncountable (EuclideanSpace' d) :=
-- proof
  EuclideanSpace'.uncountable d h₀


-- created on 2026-10-22
-- updated on 2026-12-31
