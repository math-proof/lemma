import Instance.Data.Tensor.Tensor
import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.DataGetToVector.as.ArraySliceData
import Lemma.Tensor.ValDataGetToVector.eq.ValArraySliceData.of.GtGet_0.GtLength_0
open Tensor List Vector Nat


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  have := GtLength.of.GtLength_0 h X i
  X[i].data ≃ X.data.array_slice (i * s.tail.prod) s.tail.prod := by
-- proof
  intro h_length
  simp only [GetElem.getElem]
  simp [Tensor.get]
  simp [SEq]
  constructor
  .
    rw [Prod.eq.Mul_ProdTail.of.GtLength_0 h]
    simp [Le_SubMulS.of.Lt]
  .
    apply HEq.of.Val
    rw [ValDataGetToVector.eq.ValArraySliceData.of.GtGet_0.GtLength_0 (by assumption)]
    apply i.isLt

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  have := GtLength.of.GtLength_0.ndarray h X i
  Function.SEq X[i].data
    (Function.array_slice X.data (i * s.tail.prod) s.tail.prod) := by
-- proof
  intro h_length
  cases s with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons n t =>
    have hget : X.toVector i = X[i] := rfl
    rw [← hget]
    simpa only [List.tail_cons] using DataGetToVector.as.ArraySliceData.ndarray X i


-- created on 2025-06-29
-- updated on 2026-12-15
