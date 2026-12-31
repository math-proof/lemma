import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_3_2.Part8
open Remark_1_3_10


/--
[f_lifted_zero_at_zero](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_3_2.lean)
-/
@[path]
private lemma main
  {x : EuclideanSpace' 1}
-- given
  (h₀ : EuclideanSpace'.equiv_Real x = 0) :
-- imply
  f_lifted x = 0 :=
-- proof
  Remark_1_3_10.f_lifted_zero_at_zero x h₀


-- created on 2026-10-22
-- updated on 2026-12-31
