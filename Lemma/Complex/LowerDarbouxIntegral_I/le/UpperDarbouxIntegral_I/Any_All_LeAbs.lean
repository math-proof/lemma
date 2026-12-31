import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_3.Part6
open BoundedInterval
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I: BoundedInterval}
-- given
  (h₀: ∃ M, ∀ x ∈ I, |f x| ≤ M) :
-- imply
  LowerDarbouxIntegral f I ≤ UpperDarbouxIntegral f I :=
-- proof
  lower_darboux_le_upper_darboux h₀


-- created on 2026-10-22
-- updated on 2027-01-01
