import Lemma.Tensor.ToVector.eq.MapRange_Get
import Lemma.Tensor.GetDiv.eq.DivGet
import Instance.HDiv.Function.Type.Function
import Lemma.Tensor.Div.eq.Div_Reshape
open Tensor Vector


@[path]
private lemma main
  [Div α]
-- given
  (X : Tensor α (n :: s))
  (A : Tensor α []) :
-- imply
  (X / A).toVector = X.toVector / A.reshape (n :: s).tail (by simp) := by
-- proof
  repeat rw [ToVector.eq.MapRange_Get.fin]
  ext i
  repeat erw [GetMap.eq.UFnGet.fin]
  rw [EqGetRange.fin]
  erw [GetDiv.eq.DivGet.fin (A := A)]
  erw [Div.eq.Div_Reshape]

@[path]
private lemma ndarray
  [Div α]
-- given
  (X : NDArray α (n :: s))
  (A : NDArray α []) :
-- imply
  (X / A).toVector = X.toVector / A.reshape (n :: s).tail (by simp) := by
-- proof
  funext i
  apply congrArg NDArray.mk
  funext j
  simp only [NDArray.toVector, NDArray.reshape, HDiv.hDiv]
  grind


-- created on 2025-09-24
-- updated on 2026-12-22
