import Lemma.Tensor.LengthTensorMapData.eq.Length
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.ProdTake_1.eq.Length.of.GtLength_0
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.GetSplitAt_1.eq.GetUnflattenCast
import Lemma.Bool.EqCast.of.SEq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetUnflatten.eq.Get_AddMul
import Def.Tensor.Nat
import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.List.List.Basic
import Lemma.List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength
import Def.Tensor.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
import Instance.Zero.Tensor
import Instance.One.Tensor
import Instance.NatCast.Tensor
import Instance.NNRatCast.Tensor
import Instance.Add.Tensor
import Instance.HAdd.Tensor.Type.Tensor
import Instance.HAdd.Tensor.Tensor.Tensor
import Instance.HSub.Tensor.Type.Tensor
import Instance.HSub.Tensor.Tensor.Tensor
import Instance.Mul.Tensor
import Instance.HMul.Tensor.Tensor.Tensor
import Instance.HMul.Type.Tensor.Tensor
import Instance.HMul.Tensor.Type.Tensor
import Instance.Div.Tensor
import Instance.HDiv.Tensor.Type.Tensor
import Instance.HDiv.Tensor.Tensor.Tensor
import Instance.Neg.Tensor
import Instance.Inv.Tensor
import Instance.Sub.Tensor
import Instance.SMul.Nat.Tensor
import Instance.SMul.Int.Tensor
import Instance.Pow.Tensor.Nat
import Instance.Pow.Tensor.Int
import Instance.LE.Tensor
import Instance.LT.Tensor
import Def.Tensor_Append.Tensor_Append.Tensor_Append
import Def.ListNat.SimeqSize_FinProd
import Def.Tensor.Tensor.DvdProdS.ListNat
import Def.Data.Tensor.Unsqueeze
import Def.Tensor.Tensor_Set.Nat.FinLength
import Notation.Data.Tensor.Permute
import Def.Tensor.Type
import Def.Tensor_Cons_Cons.Tensor_Cons_ConsAdd.Tensor_Cons_Cons
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Def.Tensor_Cons.Tensor_ConsAdd.Tensor_Cons
import Def.Slice.FunFinS.Nat
import Lemma.Nat.Le_Sub_1.of.Lt
import Lemma.Nat.LtAddS.is.Lt
import Lemma.Nat.MulMul.eq.Mul_Mul
import Lemma.List.HeadD.eq.Get_0.GtLength_0
import Lemma.List.EqConsGet_0Tail.GtLength_0
import Lemma.Tensor.GtLength_0.of.GtLength_0
import Def.Tensor.Tensor_Drop_Length.In_CartesianProductTake_Length.ListNat
import Def.Tensor.Tensor_AppendMapEnumerate_Fun_LengthIndex_Drop_Length.ListSlice
open Tensor List Nat Vector Bool


@[path]
private lemma main
  {X : Tensor α s}
-- given
  (f : α → α)
  (i : Fin X.length) :
-- imply
  (⟨X.data.map f⟩ : Tensor α s).get ⟨i, by simp [LengthTensorMapData.eq.Length X f]⟩ = (⟨(X.get i).data.map f⟩ : Tensor α s.tail) := by
-- proof
  apply Eq.of.EqDataS
  simp [Tensor.get]
  simp [Tensor.toVector]
  have h_take_1 := ProdTake_1.eq.HeadD_1 s
  have h_length := ProdTake_1.eq.Length.of.GtLength_0 (Gt_0 i)
  rw [GetCast_Map.eq.UFnGet.of.Eq.Lt (by simp [h_length]) h_take_1]
  simp only [GetElem.getElem]
  rw [GetSplitAt_1.eq.GetUnflattenCast.fin]
  apply EqCast.of.SEq
  apply SEq.of.All_EqGetS.Eq (by simp)
  intro j
  simp only [GetElem.getElem]
  simp [GetUnflatten.eq.Get_AddMul.fin]
  have h_s := Prod.eq.MulProdS s 1
  rw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin _ h_s]
  apply congrArg
  rw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin (by simp [h_length]) h_take_1]
  simp
  rw [GetSplitAt_1.eq.GetUnflattenCast.fin]
  rw [GetCast.eq.Get.of.Eq.fin (by simp)]
  simp [GetUnflatten.eq.Get_AddMul.fin]
  rw [GetCast.eq.Get.of.Eq.fin h_s]

@[path]
private lemma ndarray
  {X : NDArray α s}
-- given
  (f : α → α)
  (i : Fin X.length) :
-- imply
  (X.map f).get (Fin.cast (LengthTensorMapData.eq.Length.ndarray X f).symm i) =
    (X.get i).map f := by
-- proof
  cases s with
  | nil => exact Fin.elim0 i
  | cons n tail =>
    apply congrArg NDArray.mk
    funext j
    rfl


-- created on 2025-10-08
-- updated on 2026-12-13
