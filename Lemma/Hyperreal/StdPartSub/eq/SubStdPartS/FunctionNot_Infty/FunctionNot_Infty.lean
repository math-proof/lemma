import Lemma.Hyperreal.Infinite.is.InfiniteNeg
import Lemma.Hyperreal.StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite
import Lemma.Hyperreal.StNeg.eq.NegSt
import Lemma.Int.Sub.eq.Add_Neg
open Hyperreal Int ArchimedeanClass


@[path]
private lemma main
  {x y : ℝ*}
-- given
  (h_a : ¬x → ∞)
  (h_b : ¬y → ∞) :
-- imply
  stdPart (x - y) = stdPart x - stdPart y := by
-- proof
  rw [Sub.eq.Add_Neg]
  rw [StdPartAdd.eq.AddStdPartS.NotInfinite.NotInfinite h_a]
  ·
    rw [StNeg.eq.NegSt]
    rw [Sub.eq.Add_Neg]
  ·
    rwa [InfiniteNeg.is.Infinite]


-- created on 2025-12-10
-- updated on 2026-10-26
