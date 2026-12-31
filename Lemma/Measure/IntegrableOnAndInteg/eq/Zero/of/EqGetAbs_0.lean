import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_11_3.Part4
open Chapter11


/-- Every function is Riemann integrable on an interval of length zero, with integral zero. -/
@[path]
private lemma main
  {f : ℝ → ℝ}
  {I : Chapter11.BoundedInterval}
-- given
  (h : I.length = 0) :
-- imply
  IntegrableOn f I ∧ integ f I = 0 :=
-- proof
  integ_on_subsingleton h


-- created on 2026-10-22
-- updated on 2027-01-01
