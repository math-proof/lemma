import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_3.Part7
open BoundedInterval UpperDarbouxIntegral
@[path]
private lemma main
  {f:ℝ → ℝ}
  {I: BoundedInterval}
-- given
  (h₀: ∃ M, ∀ x ∈ I, |f x| ≤ M) :
-- imply
  UpperDarbouxIntegral (-f) I = -LowerDarbouxIntegral f I :=
-- proof
  UpperDarbouxIntegral.neg h₀


-- created on 2026-10-22
-- updated on 2027-01-01
