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
import Lemma.Tensor.GtLength.of.Eq
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B) :
-- imply
  ∀ i : Fin A.length, A.get i ≃ B.get ⟨i, GtLength.of.Eq h i⟩ := by
-- proof
  let ⟨h_s, h⟩ := h
  intro i
  subst h_s
  have := HEq.eq h
  aesop

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ≃ B) :
-- imply
  ∀ i : Fin A.length, A.get i ≃ B.get ⟨i, GtLength.of.Eq.ndarray h i⟩ := by
-- proof
  let ⟨h_s, h⟩ := h
  intro i
  subst h_s
  have := HEq.eq h
  aesop


-- created on 2025-07-24
-- updated on 2026-12-12
