import Lemma.List.ProdDropInsertIdxEraseIdx.eq.ProdDrop_Add_1.GtLength
import Lemma.Tensor.DataKeepdim.as.FlattenMapSplitAtCast_Data
import Lemma.Tensor.ExpAdd.eq.MulExpS
import Lemma.Tensor.KeepdimExp.eq.ExpKeepdim
import Lemma.Tensor.Softmax.eq.One.of.LeLength
import Lemma.Tensor.SumMul_Keepdim.eq.MulSum
import Lemma.Vector.RepeatMul.eq.MulRepeatS
open Fin List Nat Rat Tensor Vector


@[path]
private lemma main
  [ExpRing α]
  {d : ℕ}
-- given
  (X : Tensor α s)
  (δ : Tensor α (s.eraseIdx d)) :
-- imply
  (X + δ.keepdim).softmax d = X.softmax d := by
-- proof
  if h : s.length > d then
    unfold Tensor.softmax
    simp
    apply Eq.of.EqDataS
    simp [DataDiv.eq.DivDataS]
    simp [DataExp.eq.ExpData]
    simp [DataKeepdim.eq.Cast_FlattenMapSplitAtCast_Data (d := ⟨d, h⟩)]
    simp [DataAdd.eq.AddDataS]
    simp [@Vector.ExpAdd.eq.MulExpS]
    simp [@Tensor.ExpAdd.eq.MulExpS]
    simp [ExpKeepdim.eq.KeepdimExp]
    simp [SumMul_Keepdim.eq.MulSum]
    simp [DataMul.eq.MulDataS]
    rw [@Vector.Cast_Mul.eq.MulCastS.of.Eq]
    ·
      rw [SplitAtMul.eq.MulSplitAtS]
      ext t
      have h_t := t.isLt
      simp [GetDiv.eq.DivGetS.fin]
      simp [@Vector.GetMul.eq.MulGetS.fin]
      have h_prod : (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) = s.prod := by
        simp [Mul_Mul.eq.MulMul.comm]
        rw [MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength]
      repeat rw [GetCast.eq.Get.of.Eq.fin h_prod]
      simp only [← h_prod] at h_t
      let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
      simp [DataExp.eq.ExpData]
      simp [DataKeepdim.eq.Cast_FlattenMapSplitAtCast_Data (d := ⟨d, h⟩)]
      simp [GetExp.eq.ExpGet.fin]
      rw [GetCast.eq.Get.of.Eq.fin h_prod]
      simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
      simp [@Vector.GetMul.eq.MulGetS.fin]
      simp [RepeatMul.eq.MulRepeatS]
      simp [@Vector.GetMul.eq.MulGetS.fin]
      simp [GetRepeat.eq.Get_Mod.fin]
      simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
      repeat rw [GetCast.eq.Get.of.Eq.fin]
      ·
        simp [ProdDropInsertIdxEraseIdx.eq.ProdDrop_Add_1.GtLength h]
        simp [GetExp.eq.ExpGet.fin]
        rw [DivMulS.eq.Div.of.Ne_0]
        apply Real.NeExp_0
      repeat rw [ProdInsertIdx.eq.Prod]
    ·
      rw [ProdInsertIdx.eq.Prod]
  else
    repeat rw [Softmax.eq.One.of.LeLength (by omega)]

@[path]
private lemma ndarray
  [ExpRing α]
  {d : ℕ}
-- given
  (X : NDArray α s)
  (δ : NDArray α (s.eraseIdx d)) :
-- imply
  (X + δ.keepdim).softmax d = X.softmax d := by
-- proof
  have hrep {t : List ℕ} (A B : NDArray α t) (dim : Fin t.length)
    (n : ℕ) (j : Fin (t.set dim (n * t[dim])).prod) :
    ((A * B).repeat dim n).data j =
      (A.repeat dim n).data j * (B.repeat dim n).data j := by
    have hp : (t.set dim (n * t[dim])).prod = (t.take dim).prod * (n * (t.drop dim).prod) :=
      ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength dim.isLt n
    have hcastF {p q : ℕ} (hpq : p = q) (H : (Fin p → α) = (Fin q → α))
      (f : Fin p → α) (k : Fin q) :
      (cast H f) k = f (Fin.cast hpq.symm k) := by
      rw [Subsingleton.elim H (congrArg (fun k => Fin k → α) hpq)]
      cases hpq
      rfl
    simp only [NDArray.repeat]
    rw [hcastF hp.symm, hcastF hp.symm, hcastF hp.symm]
    rfl
  have hkeep_mul (P Q : NDArray α (s.eraseIdx d)) :
    (P * Q).keepdim = P.keepdim * Q.keepdim := by
    have hcast {u v : List ℕ} (hs : u = v) (H : NDArray α u = NDArray α v)
      (Y : NDArray α u) (i : Fin v.prod) :
      (cast H Y).data i = Y.data (Fin.cast (congrArg List.prod hs).symm i) := by
      rw [Subsingleton.elim H (congrArg (NDArray α) hs)]
      cases hs
      rfl
    apply congrArg NDArray.mk
    funext i
    change (P * Q).keepdim.data i = P.keepdim.data i * Q.keepdim.data i
    if h : d < s.length then
      rw [Keepdim.eq.Cast_RepeatUnsqueeze.ndarray (s := s) (d := ⟨d, h⟩) (X := P * Q)]
      rw [Keepdim.eq.Cast_RepeatUnsqueeze.ndarray (s := s) (d := ⟨d, h⟩) (X := P)]
      rw [Keepdim.eq.Cast_RepeatUnsqueeze.ndarray (s := s) (d := ⟨d, h⟩) (X := Q)]
      rw [hcast (by simp [EqSetInsertIdxEraseIdx.of.GtLength h]),
          hcast (by simp [EqSetInsertIdxEraseIdx.of.GtLength h]),
          hcast (by simp [EqSetInsertIdxEraseIdx.of.GtLength h])]
      have hunsq : (P * Q).unsqueeze d = P.unsqueeze d * Q.unsqueeze d := by
        apply congrArg NDArray.mk
        funext k
        if hz : (s.eraseIdx d).prod = 0 then
          exact Fin.elim0 (Fin.cast (by simpa [ProdInsertIdx.eq.Prod] using hz) k)
        else
          simp [NDArray.unsqueeze, NDArray.reshape, hz]
          rfl
      rw [hunsq]
      apply hrep
    else
      have h_le : s.length ≤ d := by omega
      rw [Keepdim.eq.Cast.of.LeLength.ndarray h_le (X := P * Q)]
      rw [Keepdim.eq.Cast.of.LeLength.ndarray h_le (X := P)]
      rw [Keepdim.eq.Cast.of.LeLength.ndarray h_le (X := Q)]
      have h_s : s.eraseIdx d = s := EqEraseIdx.of.LeLength h_le
      rw [hcast h_s, hcast h_s, hcast h_s]
      rfl
  rw [Softmax.eq.DivExp_KeepdimSumExp.ndarray (X := X + δ.keepdim) d]
  rw [Softmax.eq.DivExp_KeepdimSumExp.ndarray (X := X) d]
  rw [ExpAdd.eq.MulExpS.ndarray]
  rw [ExpKeepdim.eq.KeepdimExp.ndarray]
  rw [SumMul_Keepdim.eq.MulSum.ndarray]
  rw [hkeep_mul (P := (Exp.exp X).sum d) (Q := Exp.exp δ)]
  apply congrArg NDArray.mk
  funext i
  let a := (Exp.exp X).data i
  let b := (Exp.exp δ).keepdim.data i
  let c := ((Exp.exp X).sum d).keepdim.data i
  change a * b / (c * b) = a / c
  apply DivMulS.eq.Div.of.Ne_0
  change (Exp.exp δ).keepdim.data i ≠ 0
  rw [← ExpKeepdim.eq.KeepdimExp.ndarray (X := δ) (d := d)]
  change Exp.exp (δ.keepdim.data i) ≠ 0
  apply ExpNeZero.exp_ne_zero


-- created on 2025-12-04
-- updated on 2026-12-27
