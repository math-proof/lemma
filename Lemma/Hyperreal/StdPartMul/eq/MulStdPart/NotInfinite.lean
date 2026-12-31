import Lemma.Hyperreal.NotInfinite
import Lemma.Hyperreal.StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite
open Hyperreal ArchimedeanClass


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : ¬x → ∞)
  (r : ℝ) :
-- imply
  stdPart (x * r) = stdPart x * r := by
-- proof
  rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite h]
  ·
    simp
  ·
    apply NotInfinite


-- created on 2025-12-17
