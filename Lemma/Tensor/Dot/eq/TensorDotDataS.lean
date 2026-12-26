import Lemma.Tensor.Dot.eq.SumMul__0
import Lemma.Vector.Dot.eq.SumMul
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
import Lemma.List.Drop.eq.Nil.of.LeLength
import Lemma.List.LengthDrop.eq.SubLength
import Lemma.List.Swap.eq.PermutePermute.of.Lt.GtLength
import Lemma.List.Swap.of.Prod.eq.IteGt
import Lemma.List.EqEraseIdx.of.LeLength
import Lemma.List.Permute.eq.AppendRotateTake___Drop.of.EqVal_0
import Lemma.List.ProdPermute.eq.MulProd_ProdAppend
import Lemma.List.Permute__Neg.eq.AppendTake__RotateDrop.of.Val.eq.SubLength_1
import Lemma.List.ProdPermute__Neg.eq.MulProd_ProdDrop
import Lemma.List.ProdTake_1.eq.HeadD_1
import Lemma.List.Rotate.eq.AppendDrop__Take
import Def.Data.Tensor.Defs.Part3
import Instance.Coe.Type.Tensor
import Structure.Data.Tensor.Defs
import Instance.Coe.Tensor.Tensor
open Tensor Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A B : Tensor α [n]) :
-- imply
  A ⬝ᵥ B = (A.data ⬝ᵥ B.data : Tensor α []) := by
-- proof
  rw [Dot.eq.SumMul__0]
  apply Eq.of.EqDataS
  apply Eq.of.All_EqGetS.fin
  intro i
  fin_cases i
  repeat erw [Get_0.eq.Head.fin]
  simp [HeadDataSum.eq.SumData]
  rw [DataMul.eq.MulDataS]
  simp only [List.Vector.head]
  apply SumMul.eq.Dot

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A B : NDArray α [n]) :
-- imply
  A ⬝ᵥ B = (A.data ⬝ᵥ B.data : NDArray α []) := by
-- proof
  rw [Dot.eq.SumMul__0.ndarray]
  apply congrArg NDArray.mk
  funext i
  fin_cases i
  have hgo_cast : ∀ (k l : ℕ) (h : k = l) (f : Fin k → α),
      NDArray.sum.go k f = NDArray.sum.go l (fun j : Fin l => f[Fin.cast h.symm j]) := by
    intro k l h f
    subst l
    rfl
  change ((A * B).sum 0).data ⟨0, by simp⟩ =
    (NDArray.sum.go (n * 1) (fun j : Fin (n * 1) => A.data j * B.data j) : α)
  rw [hgo_cast (n * 1) n (Nat.mul_one n)]
  apply congrArg (NDArray.sum.go n)
  funext a
  simp only [Fin.val_cast, List.drop_succ_cons, List.drop_zero, List.prod_nil,
    Nat.zero_div, Nat.zero_mul, Nat.mul_one, Nat.zero_mod, Nat.zero_add, Nat.add_zero]
  rfl


-- created on 2026-08-08
-- updated on 2026-12-24
