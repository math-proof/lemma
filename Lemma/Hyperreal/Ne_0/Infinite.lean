import Syntax.Analysis.Real.Limits
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : x → ∞) :
-- imply
  x ≠ 0 := by
-- proof
  contrapose! h
  subst h
  simp


-- created on 2025-12-17
-- updated on 2027-01-01
