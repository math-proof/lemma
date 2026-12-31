import Lemma.Hyperreal.Infinitesimal.is.InfiniteInv
import Lemma.Hyperreal.StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite
import Lemma.Rat.Div.eq.Mul_Inv
open Hyperreal Rat ArchimedeanClass


@[path]
private lemma main
  {x y : ℝ*}
-- given
  (h_x : ¬x → ∞)
  (h_y : ¬y → 0) :
-- imply
  stdPart (x / y) = stdPart x / stdPart y := by
-- proof
  rw [Div.eq.Mul_Inv]
  rw [StdPartMul.eq.MulStdPartS.NotInfinite.NotInfinite h_x]
  ·
    simp [Div.eq.Mul_Inv]
  ·
    have h := NotInfiniteInv.of.NotInfinitesimal h_y
    aesop


-- created on 2025-12-17
-- updated on 2027-01-01
