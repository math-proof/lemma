import Lemma.Hyperreal.EqStdPartDivAddS_1.EqStdPartDiv
open Hyperreal ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h : stdPart (a / b) = 1) :
-- imply
  ¬((2 * a * b + 1) / (a² + b² + 1)) → ∞ := by
-- proof
  apply NotInfinite.NeStdPart_0
  linarith [EqStdPartDivAddS_1.EqStdPartDiv h]


-- created on 2025-12-16
-- updated on 2027-01-01
