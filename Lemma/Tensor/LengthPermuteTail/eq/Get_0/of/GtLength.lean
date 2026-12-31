import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
open List Tensor


@[path]
private lemma main
-- given
  (h : s.length > d)
  (X : Tensor α s) :
-- imply
  (X.permuteTail d).length = s[0] := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0]
  ·
    rw [GetAppend.eq.Get.of.GtLength]
    ·
      rw [GetTake.eq.Get.of.GtLengthTake]
    ·
      simpa using h
  ·
    simp
    omega

@[path]
private lemma ndarray
-- given
  (h : s.length > d)
  (X : NDArray α s) :
-- imply
  (X.permuteTail d).length = s[0] := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0.ndarray]
  ·
    rw [GetAppend.eq.Get.of.GtLength]
    ·
      rw [GetTake.eq.Get.of.GtLengthTake]
    ·
      simpa using h
  ·
    simp
    omega


-- created on 2025-12-02
-- updated on 2026-12-13
