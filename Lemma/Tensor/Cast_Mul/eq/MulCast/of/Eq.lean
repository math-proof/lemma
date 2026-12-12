import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Cast_Mul.eq.MulCast.of.Eq
open Tensor Vector


@[path]
private lemma main
  [Mul α]
-- given
  (h : s = s')
  (X : Tensor α s)
  (a : α) :
-- imply
  have h := congrArg (Tensor α) h
  cast h (X * a) = cast h X * a := by
-- proof
  apply Eq.of.EqDataS
  rw [DataMul.eq.MulData]
  simp [DataCast.eq.Cast_Data.of.Eq h]
  simp [DataMul.eq.MulData]
  rw [Cast_Mul.eq.MulCast.of.Eq]
  rw [h]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (h : s = s')
  (X : NDArray α s)
  (a : α) :
-- imply
  have h := congrArg (NDArray α) h
  cast h (X * a) = cast h X * a := by
-- proof
  subst s'
  rfl


-- created on 2025-12-01
-- updated on 2026-12-12
