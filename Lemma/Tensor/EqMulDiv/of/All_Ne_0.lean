import Lemma.Tensor.Eq.is.EqDataS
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
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.EqMulDiv.of.All_Ne_0)
- [fin 1](?lemma=Tensor.EqMulDiv.of.All_Ne_0.fin)
-/
@[path, fin 1]
private lemma main
  [GroupWithZero α]
  {B : Tensor α s}
-- given
  (h : ∀ i : Fin s.prod, B.data[i] ≠ 0)
  (A : Tensor α s) :
-- imply
  A / B * B = A := by
-- proof
  apply Eq.of.EqDataS
  ext i
  simp only [HMul.hMul, Mul.mul, HDiv.hDiv, Div.div, List.Vector.get_map₂]
  apply div_mul_cancel₀ _ (h i)

@[path]
private lemma ndarray
  [GroupWithZero α]
  {B : NDArray α s}
-- given
  (h : ∀ i : Fin s.prod, B.data i ≠ 0)
  (A : NDArray α s) :
-- imply
  A / B * B = A := by
-- proof
  simp only [HMul.hMul, Mul.mul, HDiv.hDiv, Div.div]
  apply congrArg NDArray.mk
  funext i
  exact div_mul_cancel₀ (A.data i) (h i)


-- created on 2025-12-30
-- updated on 2026-12-13
