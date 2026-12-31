import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_3_1.Part9
open AlmostAlways


/--
[AlmostAlways.mp](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_3_1.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {P Q: EuclideanSpace' d → Prop}
-- given
  (h₀: AlmostAlways P)
  (h₁: ∀ x, P x → Q x) :
-- imply
  AlmostAlways Q :=
-- proof
  AlmostAlways.mp h₀ h₁


-- created on 2026-10-22
-- updated on 2027-01-01
