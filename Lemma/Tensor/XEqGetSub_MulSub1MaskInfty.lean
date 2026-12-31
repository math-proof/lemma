import Lemma.Tensor.Eq_TensorReplicate
import Lemma.Int.Sub.eq.Zero.is.Eq
import Lemma.Int.Sub0.eq.Neg
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Nat.Sub.eq.Zero
import Lemma.Hyperreal.Sub_Infty.to.NegInfty
import Lemma.Tensor.EqGet1_1
import Lemma.Tensor.EqMul0_0
import Lemma.Tensor.GetMap.eq.MapGet
import Lemma.Tensor.GetMul.eq.MulGet
import Lemma.Tensor.GetSub.eq.SubGetS
import Lemma.Tensor.DataSub.eq.SubDataS
import Lemma.Tensor.XEq.is.XEqDataS
import Lemma.Vector.XEq.is.All_XEqGetS
import Lemma.Vector.GetSub.eq.SubGetS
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
open Hyperreal Int Nat Tensor Vector List
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.GetAdd_MulSub_1.eq.Ite_Get)
- [fin](?lemma=Tensor.GetAdd_MulSub_1.eq.Ite_Get.fin)
-/
@[path, fin]
private lemma main
  {n : ℕ}
-- given
  (p : Fin n → Fin n → Bool)
  (A : Tensor ℝ [n, n])
  (i j : Fin n) :
-- imply
  let mask : Tensor ℝ* [n, n] := [i < n] [j < n] ((p i j : Bool).toNat)
  let A : Tensor ℝ* [n, n] := A
  (A - (1 - mask) * ∞)[i, j] ≈ if p i j then
    A[i, j]
  else
    (-∞ : Tensor ℝ* []) := by
-- proof
  intro mask A'
  conv_lhs =>
    rw [GetSub.eq.SubGetS A' ((1 - mask) * ∞) i]
  simp only [List.tail_cons]
  conv_lhs =>
    erw [GetSub.eq.SubGetS A'[i] ((1 - mask) * ∞)[i] j]
  conv_lhs =>
    rw [GetMul.eq.MulGet.scalar (1 - mask) ∞ i]
  conv_lhs =>
    arg 2
    apply GetMul.eq.MulGet.scalar (1 - mask)[i] ∞ j
  conv_lhs =>
    rw [GetSub.eq.SubGetS (1 : Tensor ℝ* [n, n]) mask i]
  conv_lhs =>
    arg 2
    arg 1
    arg 1
    arg 1
    apply EqGet1_1 (i := ⟨i, by simp [Length.eq.Get_0.of.GtLength_0]⟩) (s := [n, n]) (α := ℝ*)
  conv_lhs =>
    arg 2
    arg 1
    apply GetSub.eq.SubGetS (1 : Tensor ℝ* [n]) mask[i] j
  conv_lhs =>
    arg 2
    arg 1
    arg 1
    apply EqGet1_1 (i := ⟨j, by simp [Length.eq.Get_0.of.GtLength_0]⟩) (s := [n]) (α := ℝ*)
  simp [mask]
  conv_lhs =>
    arg 2
    arg 1
    arg 2
    arg 1
    apply EqGetStack (fun i : Fin n => ([j < n] (↑(p i j).toNat : Tensor ℝ* []))) i
  conv_lhs =>
    arg 2
    arg 1
    arg 2
    apply EqGetStack (fun j : Fin n => (↑(p i j).toNat : Tensor ℝ* [])) j
  split_ifs with h_p
  ·
    simp [h_p]
    apply XEq.of.Eq
    erw [Nat.cast_one]
    erw [sub_self]
    erw [Tensor.EqMul0_0]
    erw [sub_zero]
    rfl
  ·
    simp [h_p]
    erw [Nat.cast_zero]
    erw [sub_zero]
    rw [show A' = A.map Hyperreal.ofReal from rfl]
    conv_lhs =>
      arg 1
      arg 1
      apply GetMap.eq.MapGet (X := A) Hyperreal.ofReal i
    conv_lhs =>
      arg 1
      apply GetMap.eq.MapGet (X := A[i]) Hyperreal.ofReal j
    simp [Tensor.map]
    apply XEq.of.XEqDataS
    erw [DataSub.eq.SubDataS]
    erw [DataMul.eq.MulData]
    simp [DataNeg.eq.NegData]
    apply XEq.of.All_XEqGetS.fin
    intro k
    erw [@Vector.GetSub.eq.SubGetS.fin]
    erw [@Vector.GetMul.eq.MulGet.fin]
    erw [@Vector.GetNeg.eq.NegGet.fin]
    erw [Vector.GetMap.eq.UFnGet.fin]
    fin_cases k
    erw [EqData1'1]
    erw [@_root_.List.EqGet__1.fin]
    simp only [one_mul]
    conv_rhs =>
      erw [Vector.Get_0.eq.Head.fin]
    conv_rhs =>
      simp [List.Vector.head]
    apply Sub_Infty.to.NegInfty

@[path]
private lemma ndarray
  {n : ℕ}
-- given
  (p : Fin n → Fin n → Bool)
  (A : NDArray ℝ [n, n])
  (i j : Fin n) :
-- imply
  let mask : NDArray ℝ* [n, n] := [i : n] [j : n] ((p i j : Bool).toNat)
  let A : NDArray ℝ* [n, n] := A
  (A - (1 - mask) * ∞)[i, j] ≈ if p i j then
    A[i, j]
  else
    (-∞ : NDArray ℝ* []) := by
-- proof
  intro mask A'
  conv_lhs =>
    rw [GetSub.eq.SubGetS.ndarray A' ((1 - mask) * ∞) i]
  simp only [List.tail_cons]
  conv_lhs =>
    erw [GetSub.eq.SubGetS.ndarray A'[i] ((1 - mask) * ∞)[i] j]
  conv_lhs =>
    rw [GetMul.eq.MulGet.ndarray_scalar (1 - mask) ∞ i]
  conv_lhs =>
    arg 2
    apply GetMul.eq.MulGet.ndarray_scalar (1 - mask)[i] ∞ j
  conv_lhs =>
    rw [GetSub.eq.SubGetS.ndarray (1 : NDArray ℝ* [n, n]) mask i]
  conv_lhs =>
    arg 2
    arg 1
    arg 1
    arg 1
    apply EqGet1_1.ndarray (i := ⟨i, by simp [NDArray.length]⟩) (s := [n, n]) (α := ℝ*)
  conv_lhs =>
    arg 2
    arg 1
    apply GetSub.eq.SubGetS.ndarray (1 : NDArray ℝ* [n]) mask[i] j
  conv_lhs =>
    arg 2
    arg 1
    arg 1
    apply EqGet1_1.ndarray (i := ⟨j, by simp [NDArray.length]⟩) (s := [n]) (α := ℝ*)
  simp [mask]
  have hi : ↑i < n := i.isLt
  have hj : ↑j < n := j.isLt
  have hmsk :
    ([i : n][j : n] ((p i j).toNat : NDArray ℝ* []) : NDArray ℝ* [n, n])[i][j] =
      ((p i j).toNat : NDArray ℝ* []) := by
    simp only [GetElem.getElem]
    apply Eq.trans (b := (([j : n] ((p ⟨↑i, hi⟩ j).toNat : NDArray ℝ* [])).get ⟨↑j, hj⟩))
    ·
      apply congrArg (fun X : NDArray ℝ* [n] => X.get ⟨↑j, hj⟩)
      simpa only [GetElem.getElem, List.tail_cons] using
        EqGetStack.ndarray
          (f := fun k : Fin n => [j : n] ((p k j).toNat : NDArray ℝ* [])) ⟨↑i, hi⟩
    ·
      apply Eq.trans
      ·
        simpa only [GetElem.getElem, List.tail_cons] using
          EqGetStack.ndarray
            (f := fun k : Fin n => ((p ⟨↑i, hi⟩ k).toNat : NDArray ℝ* [])) ⟨↑j, hj⟩
      · congr 1
  erw [hmsk]
  split_ifs with h_p
  ·
    simp [h_p]
    apply XEq.of.XEqDataS.ndarray
    intro k
    fin_cases k
    let a : ℝ* := A'[i][j].data ⟨0, Nat.zero_lt_one⟩
    let o : ℝ* := (1 : NDArray ℝ* []).data ⟨0, Nat.zero_lt_one⟩
    change a - (o - o) * ω ≈ a
    have ho : o = (1 : ℝ*) := rfl
    rw [ho]
    simp
  ·
    simp [h_p]
    apply XEq.of.XEqDataS.ndarray
    intro k
    fin_cases k
    let av : ℝ* := A'[i][j].data ⟨0, Nat.zero_lt_one⟩
    change av - ((1 : ℝ*) - (0 : ℝ*)) * ω ≈ -ω
    simp only [sub_zero, one_mul]
    have hav : av = Hyperreal.ofReal (A[i][j].data ⟨0, Nat.zero_lt_one⟩) := by
      dsimp [av, A']
      rfl
    rw [hav]
    apply Sub_Infty.to.NegInfty


-- created on 2025-12-06
-- updated on 2026-12-31
