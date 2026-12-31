import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_3_2.Part8
open Remark_1_3_10


/--
[sublevel_set_measurable](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_3_2.lean)
-/
@[path]
private lemma main
  {t : EReal}
-- given
  (h₀ : t > 0)
  (h₁ : t < 1) :
-- imply
  LebesgueMeasurable {x : EuclideanSpace' 1 | f_lifted x ≤ t} :=
-- proof
  Remark_1_3_10.sublevel_set_measurable t h₀ h₁


-- created on 2026-10-22
-- updated on 2026-12-31
