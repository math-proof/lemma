import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part7
open BoundedInterval Box


/--
[dist_le_diameter](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_1.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {B: Box d}
  {x y: EuclideanSpace' d}
-- given
  (h₀: x ∈ B.toSet)
  (h₁: y ∈ B.toSet) :
-- imply
  √(∑ i, (x i - y i)^2) ≤ B.diameter :=
-- proof
  Box.dist_le_diameter B h₀ h₁


-- created on 2026-10-22
-- updated on 2026-12-31
