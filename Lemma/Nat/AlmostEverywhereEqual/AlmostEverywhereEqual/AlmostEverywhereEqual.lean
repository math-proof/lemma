import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_3_1.Part9
open AlmostEverywhereEqual


/--
[AlmostEverywhereEqual.trans](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_3_1.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {f g h: EuclideanSpace' d → X}
-- given
  (h₀: AlmostEverywhereEqual f g)
  (h₁: AlmostEverywhereEqual g h) :
-- imply
  AlmostEverywhereEqual f h :=
-- proof
  AlmostEverywhereEqual.trans h₀ h₁


-- created on 2026-10-22
-- updated on 2026-12-31
