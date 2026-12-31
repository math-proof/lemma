import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Map₂.eq.Map.of.Eq_1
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


@[path]
private lemma main
  [Mul α]
-- given
  (X Y : Tensor α []) :
-- imply
  X * Y = Mul.mul X Y := by
-- proof
  apply Eq.of.EqDataS
  simp [HMul.hMul, Mul.mul]
  erw [Map₂.eq.Map.of.Eq_1 (n := [].prod) (by rfl)]
  rfl

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X Y : NDArray α []) :
-- imply
  X * Y = Mul.mul X Y := by
-- proof
  simp only [HMul.hMul, Mul.mul, NDArray.mk.injEq]
  funext i
  congr 2
  apply Fin.ext
  have hi : i.val < 1 := by
    have := i.isLt
    simpa [List.prod] using this
  change (0 : ℕ) = i.val
  omega

@[path]
private lemma Comm
  [CommMagma α]
-- given
  (X Y : Tensor α []) :
-- imply
  Mul.mul X Y = Mul.mul Y X := by
-- proof
  apply Eq.of.EqDataS
  ext i
  simp [Mul.mul]
  erw [GetMul.eq.MulGetS.fin (a := X.data) (b := Y.data) (i := i)]
  erw [GetMul.eq.MulGetS.fin (a := Y.data) (b := X.data) (i := i)]
  rw [_root_.mul_comm]

@[path]
private lemma ndarray_Comm
  [CommMagma α]
-- given
  (X Y : NDArray α []) :
-- imply
  Mul.mul X Y = Mul.mul Y X := by
-- proof
  simp only [Mul.mul, NDArray.mk.injEq]
  funext i
  exact _root_.mul_comm (X.data i) (Y.data i)

@[path]
private lemma hComm
-- given
  (X Y : Tensor ℝ []) :
-- imply
  X * Y = Y * X := by
-- proof
  rw [main, main (X := Y) (Y := X)]
  apply Comm

@[path]
private lemma ndarray_hComm
-- given
  (X Y : NDArray ℝ []) :
-- imply
  X * Y = Y * X := by
-- proof
  rw [ndarray, ndarray (X := Y) (Y := X)]
  apply ndarray_Comm

@[path, comm]
private lemma nat
  [Semiring α]
  [CharZero α]
-- given
  (x : Tensor α [])
  (n : ℕ) :
-- imply
  x * (n : Tensor α []) = (n : Tensor α []) * x := by
-- proof
  repeat rw [main]
  apply Eq.of.EqDataS
  ext i
  simp only [Mul.mul]
  repeat rw [GetMul.eq.MulGetS.fin]
  have hn : (n : Tensor α []).data.get i = (n : α) := by
    fin_cases i
    rfl
  rw [hn]
  exact (Nat.cast_commute n _).symm.eq

@[path, comm]
private lemma ndarray_nat
  [Semiring α]
  [CharZero α]
-- given
  (x : NDArray α [])
  (n : ℕ) :
-- imply
  x * (n : NDArray α []) = (n : NDArray α []) * x := by
-- proof
  rw [ndarray, ndarray (X := (n : NDArray α [])) (Y := x)]
  simp only [Mul.mul, NDArray.mk.injEq]
  funext i
  exact (Nat.cast_commute n (x.data i)).symm.eq


-- created on 2026-09-02
-- updated on 2026-12-11
