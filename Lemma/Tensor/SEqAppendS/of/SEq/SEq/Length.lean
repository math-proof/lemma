import Lemma.Bool.SEq.is.Eq
import Lemma.List.Eq.EqAppendS.EqLengthS
import Batteries.Data.List.Lemmas
import Def.Data.Nat.Nat
import Instance.Data.Vector.Vector
import Lemma.Nat.Eq.Eq.UFn
import Lemma.Nat.MulMul.eq.Mul_Mul
import Lemma.Nat.Lt_Sub.of.LtAdd
import Lemma.Nat.LtMod.of.Gt_0
import Lemma.Nat.Gt_0.of.Ne_0
import Lemma.Nat.Lt.of.Prod.eq.IteGt.Ne
import Lemma.Nat.Max.of.Prod.eq.IteGt
import Lemma.Nat.EqMulDiv.of.Dvd
import Lemma.Int.NegSucc.eq.NegAdd_1
import Lemma.List.ProdInsertIdx.eq.Prod
import Lemma.List.ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength
import Lemma.List.EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail
import Lemma.List.Prod.eq.Mul_ProdTail.of.GtLength_0
import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx
import Lemma.List.InsertIdxAppend.eq.Append_InsertIdx.of.LeLength
import Lemma.List.SwapAppend.eq.Append_Swap.of.LeLength.LeLength
import Lemma.List.ProdSwap.eq.Prod
import Lemma.List.Rotate_Mod.eq.Rotate
import Lemma.List.EqPermute
import Lemma.List.EqTake.of.LeLength
import Lemma.List.EqDrop.LeLength
import Lemma.List.LengthDrop.eq.SubLength
import Lemma.List.Swap.eq.PermutePermute.of.Lt.GtLength
import Lemma.List.Swap.of.Prod.eq.IteGt
import Lemma.List.EqEraseIdx.LeLength
import Lemma.List.Permute.eq.AppendRotateTake___Drop.of.EqVal_0
import Lemma.List.ProdPermute.eq.MulProd_ProdAppend
import Lemma.List.Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1
import Lemma.List.ProdPermute__Neg.eq.MulProd_ProdDrop
import Lemma.List.ProdTake_1.eq.HeadD_1
import Lemma.List.Rotate.eq.AppendDrop__Take
import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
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
import Instance.HAppend.Tensor_Append_Cons.Tensor_Append_Cons.Tensor_Append_ConsAdd
import Instance.LE.Tensor
import Instance.LT.Tensor
import Def.Tensor.Nat
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool List


@[path]
private lemma main
  {A : Tensor α (bz ++ n :: s)}
  {B : Tensor α (bz' ++ n' :: s')}
  {A' : Tensor α (bz ++ m :: s)}
  {B' : Tensor α (bz' ++ m' :: s')}
-- given
  (h_bz : bz.length = bz'.length)
  (h : A ≃ B)
  (h' : A' ≃ B') :
-- imply
  A ++ A' ≃ (B ++ B' : Tensor α _) := by
-- proof
  have h_s := h.left
  have h_s' := h'.left
  have h_bz' := Eq.EqAppendS.EqLengthS h_bz h_s
  have h_s := Eq.EqAppendS.EqLengthS.drop h_bz h_s
  have h_s' := Eq.EqAppendS.EqLengthS.drop h_bz h_s'
  injection h_s with h_n h_s_eq
  injection h_s' with h_n' h_s_eq
  subst h_n h_n' h_s_eq h_bz'
  have h := Eq.of.SEq h
  have h' := Eq.of.SEq h'
  rw [h, h']

@[path]
private lemma ndarray
  {A : NDArray α (bz ++ n :: s)}
  {B : NDArray α (bz' ++ n' :: s')}
  {A' : NDArray α (bz ++ m :: s)}
  {B' : NDArray α (bz' ++ m' :: s')}
-- given
  (h_bz : bz.length = bz'.length)
  (h : A ＝ B)
  (h' : A' ＝ B') :
-- imply
  (A ++ A') ＝ (B ++ B') := by
-- proof
  change SEq _ _ at h h' ⊢
  have h_s := h.left
  have h_s' := h'.left
  have h_bz' := Eq.EqAppendS.EqLengthS h_bz h_s
  have h_s := Eq.EqAppendS.EqLengthS.drop h_bz h_s
  have h_s' := Eq.EqAppendS.EqLengthS.drop h_bz h_s'
  injection h_s with h_n h_s_eq
  injection h_s' with h_n' h_s_eq
  subst h_n h_n' h_s_eq h_bz'
  have h := Eq.of.SEq h
  have h' := Eq.of.SEq h'
  rw [h, h']


-- created on 2026-01-13
-- updated on 2026-12-11
