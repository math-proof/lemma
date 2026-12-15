import Lemma.Tensor.LengthData.eq.Mul_Prod.of.GtLength_0
import Lemma.Nat.Ne_0
open Tensor List Nat


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  X.data.length / s[0] ⊓ (s.prod - i * (X.data.length / s[0])) = s.tail.prod := by
-- proof
  rw [LengthData.eq.Mul_Prod.of.GtLength_0 h]
  rw [EqDivMul.of.Ne_0.left]
  ·
    apply EqMin.of.Le
    rw [Prod.eq.Mul_ProdTail.of.GtLength_0 h]
    apply Le_SubMulS.of.Lt
    apply i.isLt
  ·
    apply Ne_0 i

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  X.data.length / s[0] ⊓ (s.prod - i * (X.data.length / s[0])) = s.tail.prod := by
-- proof
  rw [LengthData.eq.Mul_Prod.of.GtLength_0.ndarray h]
  rw [EqDivMul.of.Ne_0.left]
  ·
    apply EqMin.of.Le
    rw [Prod.eq.Mul_ProdTail.of.GtLength_0 h]
    apply Le_SubMulS.of.Lt
    apply i.isLt
  ·
    apply Ne_0 i


-- created on 2025-06-29
-- updated on 2026-12-15
