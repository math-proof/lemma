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
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Instance.Coe.Type.Tensor
import Structure.Data.Tensor.Defs
import Instance.Coe.Tensor.Tensor
import Instance.Data.Tensor.Tensor
open Tensor


@[path]
private lemma main
  [Monoid α]
-- given
  (a : α)
  (n : ℕ) :
-- imply
  (a : Tensor α []) ^ n = ⟨[a ^ n], by simp⟩ := by
-- proof
  let a0 : Tensor α [] := a
  apply Eq.of.EqDataS
  apply Subtype.ext
  show (a0 ^ n).data.val = [a ^ n]
  induction n with
  | zero =>
    simp [pow_zero]
    rfl
  | succ m ih =>
    rw [pow_succ]
    simp [HMul.hMul, Mul.mul]
    cases hL : (a0 ^ m).data with
    | mk xs hxs =>
      cases hR : a0.data with
      | mk ys hys =>
        simp
        have hxs' : xs = [a ^ m] := by
          have := ih
          rwa [hL] at this
        have hys' : ys = [a] := by
          have : a0.data.val = [a] := rfl
          rwa [hR] at this
        simp [hxs', hys']
        simp [List.Vector.map₂, List.zipWith]
        exact (pow_succ a m).symm

@[path]
private lemma ndarray
  [Monoid α]
-- given
  (a : α)
  (n : ℕ) :
-- imply
  (a : NDArray α []) ^ n = ⟨fun _ => a ^ n⟩ := by
-- proof
  rfl


-- created on 2026-09-07
-- updated on 2026-12-11
