import Lemma.Tensor.LengthData.eq.Mul_Prod.of.GtLength_0
import Lemma.Nat.Ne_0
import Lemma.Tensor.DataGet.as.ArraySliceData_Mul_ProdTail.of.GtLength_0
open Tensor Nat


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  have := GtLength.of.GtLength_0 h X i
  X[i].data ≃ X.data.array_slice (i * (X.data.length / s[0])) (X.data.length / s[0]) := by
-- proof
  have h_length := LengthData.eq.Mul_Prod.of.GtLength_0 h X
  rw [h_length]
  rw [EqDivMul.of.Ne_0.left]
  ·
    apply DataGet.as.ArraySliceData_Mul_ProdTail.of.GtLength_0 h
  ·
    apply Ne_0 i

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  have := GtLength.of.GtLength_0.ndarray h X i
  Function.SEq X[i].data
    (Function.array_slice X.data (i * (X.data.length / s[0])) (X.data.length / s[0])) := by
-- proof
  have h_length := LengthData.eq.Mul_Prod.of.GtLength_0.ndarray h X
  rw [h_length]
  rw [EqDivMul.of.Ne_0.left]
  ·
    apply DataGet.as.ArraySliceData_Mul_ProdTail.of.GtLength_0.ndarray h
  ·
    apply Ne_0 i


-- created on 2025-06-29
-- updated on 2026-12-20
