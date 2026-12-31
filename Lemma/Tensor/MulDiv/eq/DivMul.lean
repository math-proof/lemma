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
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.GetMap₂.eq.BFnGetS
open Tensor Vector


/-- `(A / B) * C = (A * C) / B` for division by a 0-d tensor. -/
@[path]
private lemma main
  [Semifield α]
-- given
  (A C : Tensor α s)
  (B : Tensor α []) :
-- imply
  A / B * C = A * C / B := by
-- proof
  apply Eq.of.EqDataS
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  dsimp only [Mul.mul, HDiv.hDiv, HMul.hMul]
  erw [GetMap₂.eq.BFnGetS.fin]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap₂.eq.BFnGetS.fin]
  apply div_mul_eq_mul_div

@[path]
private lemma ndarray
  [Semifield α]
-- given
  (A C : NDArray α s)
  (B : NDArray α []) :
-- imply
  A / B * C = A * C / B := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact div_mul_eq_mul_div (A.data i) (B.data ⟨0, by simp⟩) (C.data i)

/-- `(a / B) * C = (a * C) / B` for scalar left factor. -/
@[path]
private lemma left
  [Semifield α]
-- given
  (a B : α)
  (C : Tensor α s) :
-- imply
  a / B * C = a * C / B := by
-- proof
  apply Eq.of.EqDataS
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  dsimp only [HMul.hMul, HDiv.hDiv]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  apply div_mul_eq_mul_div

@[path]
private lemma ndarray_left
  [Semifield α]
-- given
  (a B : α)
  (C : NDArray α s) :
-- imply
  a / B * C = a * C / B := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact div_mul_eq_mul_div a B (C.data i)

/-- `(A / B) * b = (A * b) / B` for scalar right factor. -/
@[path]
private lemma right
  [Semifield α]
-- given
  (A : Tensor α s)
  (b B : α) :
-- imply
  A / B * b = A * b / B := by
-- proof
  apply Eq.of.EqDataS
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  dsimp only [HMul.hMul, HDiv.hDiv]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  apply div_mul_eq_mul_div

@[path]
private lemma ndarray_right
  [Semifield α]
-- given
  (A : NDArray α s)
  (b B : α) :
-- imply
  A / B * b = A * b / B := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact div_mul_eq_mul_div (A.data i) B b


-- created on 2026-08-12
-- updated on 2026-12-13
