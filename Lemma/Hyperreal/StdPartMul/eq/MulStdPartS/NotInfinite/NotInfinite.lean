import Initialize.Tactic.Attr.Basic
import Syntax.Analysis.Real.Limits
open ArchimedeanClass


@[path]
private lemma main
  {x y : ℝ*}
-- given
  (h_x : ¬x → ∞)
  (h_y : ¬y → ∞) :
-- imply
  stdPart (x * y) = stdPart x * stdPart y :=
-- proof
  ArchimedeanClass.stdPart_mul (not_lt.mp h_x) (not_lt.mp h_y)


-- created on 2025-12-10
-- updated on 2027-01-01
