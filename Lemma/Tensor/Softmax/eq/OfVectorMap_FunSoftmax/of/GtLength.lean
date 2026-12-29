import Lemma.Finset.Sum.of.All_Eq.Eq
import Lemma.List.Get.dvd.Mul_ProdTake.of.GtLength
import Lemma.List.ProdDrop.dvd.Prod
import Lemma.List.ProdDropInsertIdxEraseIdx.eq.ProdDrop.of.GtLength
import Lemma.List.TakeEraseIdx.eq.Take
import Lemma.List.TakeInsertIdx.eq.Take
import Lemma.Nat.DivMul.eq.Mul_Div.of.Dvd
import Lemma.Nat.ModMod.eq.Mod.of.Dvd
import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.DataKeepdim.as.FlattenMapSplitAtCast_Data
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.DataSum.eq.Sum_DataSelect
import Lemma.Vector.GetExp.eq.ExpGet
import Lemma.Vector.GetRepeat.eq.Get_Mod
import Lemma.Vector.GetSum.eq.Sum_Get
open Exp Finset List Nat Tensor Vector Fin Set
set_option maxHeartbeats 500000


private lemma main_erw
  {n n' : ℕ}
-- given
  (h : n = n')
  (v : List.Vector α n)
  (i : Fin n') :
-- imply
  (cast (congrArg (List.Vector α) h) v).get i = v.get ⟨(i : ℕ), by omega⟩ := by
-- proof
  subst h
  rfl

private lemma main_k
  [Exp α]
  {d : ℕ}
  {h : s.length > d}
  {X : List.Vector α (n :: s).prod}
  {t : Fin (n * s.prod)}
  {q : Fin n}
  {r : Fin s.prod}
  {q' : Fin (n * (((s.eraseIdx d).insertIdx d 1).take d).prod)}
  {r' rₐ : Fin (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod)}
  {qₐ : Fin ((((s.eraseIdx d).insertIdx d 1).take d).prod)}
  {k : Fin s[d]}
-- given
  (h_q' : (q' : ℕ) < n * (s.take d).prod)
  (h_qₐ : (qₐ : ℕ) < (s.take d).prod)
  (h_q_div : (q : ℕ) = (t : ℕ) / s.prod)
  (h_r_mod : (r : ℕ) = (t : ℕ) % s.prod)
  (h_q'_div : (q' : ℕ) = (t : ℕ) / (s[d] * (s.drop (d + 1)).prod))
  (h_r'_mod : (r' : ℕ) = (t : ℕ) % (s[d] * (s.drop (d + 1)).prod))
  (h_qₐ_div : (qₐ : ℕ) = (r : ℕ) / (s[d] * (s.drop (d + 1)).prod))
  (h_rₐ_mod : (rₐ : ℕ) = (r : ℕ) % (s[d] * (s.drop (d + 1)).prod))
  (h_idxL : (q' : ℕ) * (s.drop (d + 1)).prod + (r' : ℕ) % (s.drop (d + 1)).prod <
    ((exp (⟨X⟩ : Tensor α (n :: s))).select ⟨d + 1, Nat.succ_lt_succ h⟩ k).data.length)
  (h_idxR : (qₐ : ℕ) * (s.drop (d + 1)).prod + (rₐ : ℕ) % (s.drop (d + 1)).prod <
    ((exp (⟨cast (by simp) ((X.splitAt 1).get ⟨(q : ℕ), by simp⟩)⟩ : Tensor α s)).select ⟨d, h⟩ k).data.length) :
-- imply
  ((exp (⟨X⟩ : Tensor α (n :: s))).select ⟨d + 1, Nat.succ_lt_succ h⟩ k).data.get
    ⟨(q' : ℕ) * (s.drop (d + 1)).prod + (r' : ℕ) % (s.drop (d + 1)).prod, h_idxL⟩ =
    ((exp (⟨cast (by simp) ((X.splitAt 1).get ⟨(q : ℕ), by simp⟩)⟩ : Tensor α s)).select ⟨d, h⟩ k).data.get
      ⟨(qₐ : ℕ) * (s.drop (d + 1)).prod + (rₐ : ℕ) % (s.drop (d + 1)).prod, h_idxR⟩ := by
-- proof
  have h_k := k.isLt
  rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
  conv_rhs => rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
  repeat erw [GetCast.eq.Get.of.Eq.fin]
  ·
    have h_dvdₑ := Get.dvd.Mul_ProdTake.of.GtLength h n
    have h_dvdₕ := Get.dvd.ProdTake.of.GtLength h
    have h_lt : ↑q' * (s.drop (d + 1)).prod + ↑r' % (s.drop (d + 1)).prod < (⟨↑↑k, ↑(n * (s.take (d + 1)).prod), ↑s[d]⟩ : Slice).length (n * (s.take (d + 1)).prod) * (s.drop (d + 1)).prod := by
      rw [LengthSlice.eq.Div.of.Lt.Dvd h_dvdₑ h_k]
      rw [DivMul.eq.Mul_Div.of.Dvd h_dvdₕ]
      rw [DivProdTake.eq.ProdTake.of.Ne_0.GtLength h (by grind)]
      apply AddMul.lt.Mul.of.Lt.Lt h_q'
      apply LtMod.of.Ne_0
      grind
    let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
    let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
    have h_qₑ := qₑ.isLt
    simp only [LengthSlice.eq.Div.of.Lt.Dvd h_dvdₑ h_k] at h_qₑ
    have h_rₑ := rₑ.isLt
    have h_lt : ↑qₐ * (s.drop (d + 1)).prod + ↑rₐ % (s.drop (d + 1)).prod < (⟨↑↑k, ↑(s.take (d + 1)).prod, ↑s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
      rw [LengthSlice.eq.Div.of.Lt.Dvd h_dvdₕ h_k]
      rw [DivProdTake.eq.ProdTake.of.Ne_0.GtLength h (by grind)]
      apply AddMul.lt.Mul.of.Lt.Lt h_qₐ
      apply LtMod.of.Ne_0
      grind
    let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
    let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
    have h_qₕ := qₕ.isLt
    simp only [LengthSlice.eq.Div.of.Lt.Dvd h_dvdₕ h_k] at h_qₕ
    have h_rₕ := rₕ.isLt
    repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
    have := GetGetSlice.eq.Get.of.GtGet.GtLength (j := k) (by grind) (by grind) ((exp (⟨X⟩ : Tensor α _)).data.splitAt ((⟨d + 1, by grind⟩ : Fin (n :: s).length) + 1))
    simp at this
    erw [this]
    have := GetGetSlice.eq.Get.of.GtGet.GtLength (j := k) (by grind) (by grind) ((exp (⟨(X.splitAt 1).get (⟨q, by grind⟩ : Fin (n * 1))⟩ : Tensor α _)).data.splitAt (d + 1))
    simp at this
    erw [this]
    simp [DataExp.eq.ExpData]
    repeat erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    erw [GetExp.eq.ExpGet.fin]
    erw [GetExp.eq.ExpGet.fin]
    erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    repeat apply congrArg
    simp [MulAdd.eq.AddMulS]
    simp [Add_Add.eq.AddAdd]
    rw [AddAdd.comm]
    conv_rhs => rw [AddAdd.comm]
    simp at h_rₕ_mod h_rₑ_mod
    rw [DivAddMul.eq.Add_Div.of.Ne_0 (by grind)] at h_qₕ_div h_qₑ_div
    simp at h_qₕ_div h_qₑ_div
    simp [h_qₕ_div, h_qₑ_div, h_rₕ_mod, h_rₑ_mod]
    simp [h_r'_mod, h_rₐ_mod, h_r_mod]
    conv_rhs => rw [ModMod.eq.Mod.of.Dvd (by apply ProdDrop.dvd.Prod)]
    conv_lhs => simp [MulMul.eq.Mul_Mul]
    rw [Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength h] at ⊢ h_qₐ_div h_q'_div
    simp only [Prod.eq.MulProdS s d] at ⊢ h_q_div h_r_mod
    rw [Mul_Mul.eq.MulMul]
    simp
    rw [h_qₐ_div, h_q'_div, h_q_div, h_r_mod]
    grind [AddMulDiv_Mul.eq.Div, ProdDrop.eq.Mul_ProdDrop_Add_1.of.GtLength h]
  ·
    have := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (by grind) (by grind) (s := s) (d := d) (i := k)
    simp at ⊢ this
    erw [this]
  ·
    have := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (by grind) (by grind) (s := n :: s) (d := d + 1) (i := k)
    simp at ⊢ this
    rw [this]

private lemma ndarray_main_k
  [Exp α]
  {d : ℕ}
  {h : s.length > d}
  {X : Fin (n :: s).prod → α}
  {t : Fin (n * s.prod)}
  {q : Fin n}
  {r : Fin s.prod}
  {q' : Fin (n * (((s.eraseIdx d).insertIdx d 1).take d).prod)}
  {r' rₐ : Fin (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod)}
  {qₐ : Fin ((((s.eraseIdx d).insertIdx d 1).take d).prod)}
  {k : Fin s[d]}
-- given
  (h_q' : (q' : ℕ) < n * (s.take d).prod)
  (h_qₐ : (qₐ : ℕ) < (s.take d).prod)
  (h_q_div : (q : ℕ) = (t : ℕ) / s.prod)
  (h_r_mod : (r : ℕ) = (t : ℕ) % s.prod)
  (h_q'_div : (q' : ℕ) = (t : ℕ) / (s[d] * (s.drop (d + 1)).prod))
  (h_r'_mod : (r' : ℕ) = (t : ℕ) % (s[d] * (s.drop (d + 1)).prod))
  (h_qₐ_div : (qₐ : ℕ) = (r : ℕ) / (s[d] * (s.drop (d + 1)).prod))
  (h_rₐ_mod : (rₐ : ℕ) = (r : ℕ) % (s[d] * (s.drop (d + 1)).prod))
  (h_idxL : (q' : ℕ) * (s.drop (d + 1)).prod + (r' : ℕ) % (s.drop (d + 1)).prod <
    ((n :: s).eraseIdx (d + 1)).prod)
  (h_idxR : (qₐ : ℕ) * (s.drop (d + 1)).prod + (rₐ : ℕ) % (s.drop (d + 1)).prod <
    (s.eraseIdx d).prod) :
-- imply
  ((exp (⟨X⟩ : NDArray α (n :: s))).select ⟨d + 1, Nat.succ_lt_succ h⟩ k).data
    ⟨(q' : ℕ) * (s.drop (d + 1)).prod + (r' : ℕ) % (s.drop (d + 1)).prod, h_idxL⟩ =
    ((exp (⟨cast (congrArg (fun m => Fin m → α) (rfl : ((n :: s).drop 1).prod = s.prod))
      (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)).select ⟨d, h⟩ k).data
      ⟨(qₐ : ℕ) * (s.drop (d + 1)).prod + (rₐ : ℕ) % (s.drop (d + 1)).prod, h_idxR⟩ := by
-- proof
  have h_k := k.isLt
  have hSL := @DataSelect.as.FlattenGetSliceSplitAtData.ndarray_simp
    α (n :: s) ⟨d + 1, Nat.succ_lt_succ h⟩
    (exp (⟨X⟩ : NDArray α (n :: s))) k
  have hSR := @DataSelect.as.FlattenGetSliceSplitAtData.ndarray_simp
    α s ⟨d, h⟩
    (exp (⟨cast (congrArg (fun m => Fin m → α) (rfl : ((n :: s).drop 1).prod = s.prod))
      (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)) k
  have hgetL := All_EqGetS.of.SEq.fun hSL
    ⟨(q' : ℕ) * (s.drop (d + 1)).prod + (r' : ℕ) % (s.drop (d + 1)).prod, h_idxL⟩
  have hgetR := All_EqGetS.of.SEq.fun hSR
    ⟨(qₐ : ℕ) * (s.drop (d + 1)).prod + (rₐ : ℕ) % (s.drop (d + 1)).prod, h_idxR⟩
  simp only [GetElem.fin] at hgetL hgetR
  rw [hgetL, hgetR]
  have h_dvdₑ := Get.dvd.Mul_ProdTake.of.GtLength h n
  have h_dvdₕ := Get.dvd.ProdTake.of.GtLength h
  have h_ltL : ↑q' * (s.drop (d + 1)).prod + ↑r' % (s.drop (d + 1)).prod <
      (⟨↑↑k, ↑(n * (s.take (d + 1)).prod), ↑s[d]⟩ : Slice).length (n * (s.take (d + 1)).prod) * (s.drop (d + 1)).prod := by
    rw [LengthSlice.eq.Div.of.Lt.Dvd h_dvdₑ h_k]
    rw [DivMul.eq.Mul_Div.of.Dvd h_dvdₕ]
    rw [DivProdTake.eq.ProdTake.of.Ne_0.GtLength h (by grind)]
    apply AddMul.lt.Mul.of.Lt.Lt h_q'
    apply LtMod.of.Ne_0
    grind
  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_ltL
  let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
  have h_qₑ := qₑ.isLt
  simp only [LengthSlice.eq.Div.of.Lt.Dvd h_dvdₑ h_k] at h_qₑ
  have h_rₑ := rₑ.isLt
  have h_ltR : ↑qₐ * (s.drop (d + 1)).prod + ↑rₐ % (s.drop (d + 1)).prod <
      (⟨↑↑k, ↑(s.take (d + 1)).prod, ↑s[d]⟩ : Slice).length (s.take (d + 1)).prod * (s.drop (d + 1)).prod := by
    rw [LengthSlice.eq.Div.of.Lt.Dvd h_dvdₕ h_k]
    rw [DivProdTake.eq.ProdTake.of.Ne_0.GtLength h (by grind)]
    apply AddMul.lt.Mul.of.Lt.Lt h_qₐ
    apply LtMod.of.Ne_0
    grind
  let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_ltR
  let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
  have h_qₕ := qₕ.isLt
  simp only [LengthSlice.eq.Div.of.Lt.Dvd h_dvdₕ h_k] at h_qₕ
  have h_rₕ := rₕ.isLt
  let idxL := (q' : ℕ) * (s.drop (d + 1)).prod + (r' : ℕ) % (s.drop (d + 1)).prod
  let idxR := (qₐ : ℕ) * (s.drop (d + 1)).prod + (rₐ : ℕ) % (s.drop (d + 1)).prod
  have htakeL : ((n :: s).take (d + 1 + 1)).prod = n * (s.take (d + 1)).prod := by
    simp
  have hdropL : ((n :: s).drop (d + 1 + 1)).prod = (s.drop (d + 1)).prod := by
    simp
  have h_ltL' :
    idxL <
      (⟨↑k, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]'(Nat.succ_lt_succ h)⟩ : Slice).length
        ((n :: s).take (d + 1 + 1)).prod * ((n :: s).drop (d + 1 + 1)).prod := by
    simpa [idxL, htakeL, hdropL] using h_ltL
  have hcastL :
    Fin.cast hSL.left (⟨idxL, h_idxL⟩ : Fin ((n :: s).eraseIdx (d + 1)).prod) =
      ⟨idxL, h_ltL'⟩ := by
    apply Fin.ext
    exact Fin.val_cast _ _
  have hcastR :
    Fin.cast hSR.left (⟨idxR, h_idxR⟩ : Fin (s.eraseIdx d).prod) =
      ⟨idxR, h_ltR⟩ := by
    apply Fin.ext
    exact Fin.val_cast _ _
  rw [hcastL, hcastR]
  change
    (Function.flatten
      (Function.getSliceFin (Function.splitAt (exp (⟨X⟩ : NDArray α (n :: s))).data (d + 1 + 1))
        ⟨↑k, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]'(Nat.succ_lt_succ h)⟩))[idxL]'h_ltL' =
    (Function.flatten
      (Function.getSliceFin
        (Function.splitAt
          (exp (⟨cast (congrArg (fun m => Fin m → α) (rfl : ((n :: s).drop 1).prod = s.prod))
            (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)).data
          (d + 1))
        ⟨↑k, (s.take (d + 1)).prod, s[d]⟩))[idxR]'h_ltR
  have hflatL := GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₑ) (j := rₑ) h_qₑrₑ
    (Function.getSliceFin
      (Function.splitAt (exp (⟨X⟩ : NDArray α (n :: s))).data (d + 1 + 1))
      ⟨↑k, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]'(Nat.succ_lt_succ h)⟩)
  have hflatR := GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₕ) (j := rₕ) h_qₕrₕ
    (Function.getSliceFin
      (Function.splitAt
        (exp (⟨cast (congrArg (fun m => Fin m → α) (rfl : ((n :: s).drop 1).prod = s.prod))
          (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)).data
        (d + 1))
      ⟨↑k, (s.take (d + 1)).prod, s[d]⟩)
  erw [hflatL]
  erw [hflatR]
  have hlen_qₑ :
    (⟨↑k, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]'(Nat.succ_lt_succ h)⟩ : Slice).length
      ((n :: s).take (d + 1 + 1)).prod =
      (⟨↑k, n * (s.take (d + 1)).prod, s[d]⟩ : Slice).length (n * (s.take (d + 1)).prod) := by
    simp
  have h_qₑ' :
    (qₑ : ℕ) <
      (⟨↑k, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]'(Nat.succ_lt_succ h)⟩ : Slice).length
        ((n :: s).take (d + 1 + 1)).prod := by
    simpa [hlen_qₑ] using qₑ.isLt
  let qₑ' : Fin
    ((⟨↑k, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]'(Nat.succ_lt_succ h)⟩ : Slice).length
      ((n :: s).take (d + 1 + 1)).prod) :=
    ⟨qₑ, h_qₑ'⟩
  have hsliceL := GetGetSlice.eq.Get.of.GtGet.GtLength.fun
    (s := n :: s) (d := d + 1) (j := k) (Nat.succ_lt_succ h) h_k
    (Function.splitAt (exp (⟨X⟩ : NDArray α (n :: s))).data (d + 1 + 1)) qₑ'
  have hsliceR := GetGetSlice.eq.Get.of.GtGet.GtLength.fun
    (s := s) (d := d) (j := k) h h_k
    (Function.splitAt
      (exp (⟨cast (congrArg (fun m => Fin m → α) (rfl : ((n :: s).drop 1).prod = s.prod))
        (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)).data
      (d + 1)) qₕ
  have hgetSliceL :
    (Function.getSliceFin (Function.splitAt (exp (⟨X⟩ : NDArray α (n :: s))).data (d + 1 + 1))
      ⟨↑k, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]'(Nat.succ_lt_succ h)⟩)[qₑ] =
      Function.getSliceFin (Function.splitAt (exp (⟨X⟩ : NDArray α (n :: s))).data (d + 1 + 1))
        ⟨↑k, ((n :: s).take (d + 1 + 1)).prod, (n :: s)[d + 1]'(Nat.succ_lt_succ h)⟩ qₑ' :=
    rfl
  have hgetSliceR :
    (Function.getSliceFin
      (Function.splitAt
        (exp (⟨cast (congrArg (fun m => Fin m → α) (rfl : ((n :: s).drop 1).prod = s.prod))
          (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)).data
        (d + 1))
      ⟨↑k, (s.take (d + 1)).prod, s[d]⟩)[qₕ] =
      Function.getSliceFin
        (Function.splitAt
          (exp (⟨cast (congrArg (fun m => Fin m → α) (rfl : ((n :: s).drop 1).prod = s.prod))
            (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)).data
          (d + 1))
        ⟨↑k, (s.take (d + 1)).prod, s[d]⟩ qₕ :=
    rfl
  erw [hgetSliceL, hgetSliceR]
  simp only [GetElem.fin] at hsliceL hsliceR
  erw [hsliceL]
  erw [hsliceR]
  rw [DataExp.eq.ExpData.ndarray]
  conv_rhs => rw [DataExp.eq.ExpData.ndarray]
  unfold Function.splitAt
  simp only [GetElem.getElem]
  apply congrArg (exp (α := α))
  have hdrop1 : ((n :: s).drop 1).prod = s.prod := rfl
  erw [GetCast.eq.Get.of.Eq.fun hdrop1]
  apply congrArg X
  apply Fin.ext
  simp only [Fin.val_cast]
  have hqₑ' : (qₑ' : ℕ) = qₑ := rfl
  have hgetL : (n :: s)[d + 1]'(Nat.succ_lt_succ h) = s[d] := rfl
  simp [hqₑ', hgetL]
  rw [h_rₑ_mod, h_qₑ_div, h_rₕ_mod, h_qₕ_div]
  simp [h_r'_mod, h_rₐ_mod]
  have hdrop_pos : 0 < (s.drop (d + 1)).prod := by
    apply Nat.pos_of_ne_zero
    intro hz
    have := rₑ.isLt
    simp [hz] at this
  have hmodL : (↑q' * (s.drop (d + 1)).prod + ↑t % (s.drop (d + 1)).prod) % (s.drop (d + 1)).prod =
      ↑t % (s.drop (d + 1)).prod := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hdrop_pos)]
  have hdivL : (↑q' * (s.drop (d + 1)).prod + ↑t % (s.drop (d + 1)).prod) / (s.drop (d + 1)).prod = ↑q' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdrop_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hdrop_pos),
      Nat.zero_add]
  have hmodR : (↑qₐ * (s.drop (d + 1)).prod + ↑r % (s.drop (d + 1)).prod) % (s.drop (d + 1)).prod =
      ↑r % (s.drop (d + 1)).prod := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hdrop_pos)]
  have hdivR : (↑qₐ * (s.drop (d + 1)).prod + ↑r % (s.drop (d + 1)).prod) / (s.drop (d + 1)).prod = ↑qₐ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hdrop_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hdrop_pos),
      Nat.zero_add]
  rw [hdivL, hdivR]
  have hr_mod : ↑r % (s.drop (d + 1)).prod = ↑t % (s.drop (d + 1)).prod := by
    rw [h_r_mod]
    exact ModMod.eq.Mod.of.Dvd (k := ↑t) (ProdDrop.dvd.Prod (s := s) (d := d + 1))
  rw [hr_mod]
  have hdropd : (s.drop d).prod = s[d] * (s.drop (d + 1)).prod :=
    (Mul_ProdDrop_Add_1.eq.ProdDrop.of.GtLength h).symm
  have hq' : (↑q' : ℕ) = ↑t / (s.drop d).prod := by
    rw [h_q'_div, hdropd]
  have hqₐ : (↑qₐ : ℕ) = ↑r / (s.drop d).prod := by
    rw [h_qₐ_div, hdropd]
  have hsprod : s.prod = (s.take d).prod * s[d] * (s.drop (d + 1)).prod := by
    rw [← List.prod_take_mul_prod_drop s (d + 1), List.prod_take_succ s d h]
  have ht : (↑t : ℕ) = ↑q * s.prod + ↑r := calc
    _ = s.prod * (↑t / s.prod) + ↑t % s.prod := (Nat.div_add_mod _ _).symm
    _ = s.prod * ↑q + ↑r := by rw [← h_q_div, ← h_r_mod]
    _ = ↑q * s.prod + ↑r := by rw [Nat.mul_comm]
  rw [hq', hqₐ, ht]
  simp [hsprod, hdropd]
  have hsd : 0 < s[d] := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hprod_pos : 0 < s[d] * (s.drop (d + 1)).prod := Nat.mul_pos hsd hdrop_pos
  have hmul :
    ↑q * ((s.take d).prod * s[d] * (s.drop (d + 1)).prod) =
      s[d] * (s.drop (d + 1)).prod * (↑q * (s.take d).prod) := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hmul, Nat.add_comm, Nat.mul_add_div hprod_pos, Nat.add_comm]
  simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

private lemma main_keep
  [Exp α]
  {d : ℕ}
  {X : List.Vector α (n :: s).prod}
  {t : Fin (n * s.prod)}
  {q : Fin n}
  {r : Fin s.prod}
-- given
  (h : s.length > d)
  (h_qr : (t : ℕ) = (q : ℕ) * s.prod + (r : ℕ)) :
-- imply
  ((exp (⟨X⟩ : Tensor α (n :: s))).sum (d + 1)).keepdim.data.get t =
    ((exp (⟨cast (by grind) ((X.splitAt 1).get ⟨(q : ℕ), by grind⟩)⟩ : Tensor α s)).sum d).keepdim.data.get r := by
-- proof
  have h_t := t.isLt
  let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
  have h_q := q.isLt
  have h_r := r.isLt
  rw [DataKeepdim.eq.Cast_FlattenMapSplitAtCast_Data (d := ⟨d + 1, by grind⟩)]
  rw [DataKeepdim.eq.Cast_FlattenMapSplitAtCast_Data (d := ⟨d, by grind⟩)]
  simp
  have h_prod : (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) = s.prod := by
    simp [Mul_Mul.eq.MulMul.comm]
    apply MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength
  repeat rw [GetCast.eq.Get.of.Eq.fin (by grind)]
  have h_lt : t < n * (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) := by
    simp [Mul_Mul.eq.MulMul.comm]
    simp [MulMul.eq.Mul_Mul]
    rwa [MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength]
  let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
  let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
  have h_q' := q'.isLt
  have h_r' := r'.isLt
  have h_lt : r < (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) := by
    simp [Mul_Mul.eq.MulMul.comm]
    rwa [MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength]
  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
  have h_qₐ := qₐ.isLt
  simp [TakeInsertIdx.eq.Take, TakeEraseIdx.eq.Take] at h_q' h_qₐ
  have h_rₐ := rₐ.isLt
  repeat erw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
  simp
  conv_lhs => erw [GetMap.eq.UFnGet.fin]
  repeat erw [GetRepeat.eq.Get_Mod.fin]
  repeat erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  simp [ProdDropInsertIdxEraseIdx.eq.ProdDrop.of.GtLength h] at ⊢ h_rₐ h_q'_div h_r'_mod h_qₐ_div h_rₐ_mod
  rw [DataSum.eq.Sum_DataSelect (d := ⟨d + 1, by grind⟩)]
  rw [DataSum.eq.Sum_DataSelect (d := ⟨d, by grind⟩)]
  have h_prod : (s.eraseIdx d).prod = ((s.eraseIdx d).insertIdx d 1).prod := by
    simp [ProdInsertIdx.eq.Prod]
  have hlen : ((n :: s).eraseIdx (d + 1)).prod = n * ((s.eraseIdx d).insertIdx d 1).prod := by
    simp [h_prod]
  conv_lhs => erw [main_erw hlen]
  conv_rhs => erw [main_erw (by simp [h_prod])]
  repeat erw [GetSum.eq.Sum_Get.fin]
  apply Sum.of.All_Eq.Eq (by simp)
  intro k
  apply main_k (h := h) (X := X) (t := t) (q := q) (r := r) (q' := q') (r' := r') (rₐ := rₐ) (qₐ := qₐ) (k := k) h_q' h_qₐ h_q_div h_r_mod h_q'_div h_r'_mod h_qₐ_div h_rₐ_mod

private lemma ndarray_main_keep
  [Exp α]
  {d : ℕ}
  {X : Fin (n :: s).prod → α}
  {t : Fin (n * s.prod)}
  {q : Fin n}
  {r : Fin s.prod}
-- given
  (h : s.length > d)
  (h_qr : (t : ℕ) = (q : ℕ) * s.prod + (r : ℕ)) :
-- imply
  ((exp (⟨X⟩ : NDArray α (n :: s))).sum (d + 1)).keepdim.data
    (Fin.cast (by simp [List.prod_cons]) t) =
    ((exp (⟨cast (congrArg (fun m => Fin m → α) (rfl : ((n :: s).drop 1).prod = s.prod))
      (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)).sum d).keepdim.data r := by
-- proof
  have h_t := t.isLt
  let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
  have h_q := q.isLt
  have h_r := r.isLt
  let t' : Fin (n :: s).prod := Fin.cast (by simp [List.prod_cons]) t
  have hKL := DataKeepdim.as.FlattenMapSplitAtCast_Data.ndarray
    (s := n :: s) (d := ⟨d + 1, Nat.succ_lt_succ h⟩)
    ((exp (⟨X⟩ : NDArray α (n :: s))).sum (d + 1))
  have hKR := DataKeepdim.as.FlattenMapSplitAtCast_Data.ndarray
    (s := s) (d := ⟨d, h⟩)
    ((exp (⟨cast (congrArg (fun m => Fin m → α) (rfl : ((n :: s).drop 1).prod = s.prod))
      (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)).sum d)
  have hgetKL := All_EqGetS.of.SEq.fun hKL t'
  have hgetKR := All_EqGetS.of.SEq.fun hKR r
  simp only [GetElem.fin] at hgetKL hgetKR
  change ((exp (⟨X⟩ : NDArray α (n :: s))).sum (d + 1)).keepdim.data t' = _
  rw [hgetKL, hgetKR]
  have h_prod : (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) = s.prod := by
    simp [Mul_Mul.eq.MulMul.comm]
    apply MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength
  have h_ltL : (t : ℕ) <
      n * (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) := by
    simp [Mul_Mul.eq.MulMul.comm]
    simp [MulMul.eq.Mul_Mul]
    rwa [MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength]
  let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_ltL
  let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
  have h_q' := q'.isLt
  have h_r' := r'.isLt
  have h_ltR : (r : ℕ) <
      (((s.eraseIdx d).insertIdx d 1).take d).prod * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) := by
    simp [Mul_Mul.eq.MulMul.comm]
    rwa [MulProdInsertIdxEraseIdx.eq.Prod.of.GtLength]
  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_ltR
  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
  have h_qₐ := qₐ.isLt
  simp [TakeInsertIdx.eq.Take, TakeEraseIdx.eq.Take] at h_q' h_qₐ
  have h_rₐ := rₐ.isLt
  have ht' : (t' : ℕ) = t := Fin.val_cast _ _
  have hr' : (Fin.cast hKR.left r : ℕ) = r := Fin.val_cast _ _
  have hinnerL :
    (n :: s).get ⟨d + 1, Nat.succ_lt_succ h⟩ * ((((n :: s).eraseIdx (d + 1)).insertIdx (d + 1) 1).drop (d + 1)).prod =
      s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod := by
    simp
  have h_q'r'' : (Fin.cast hKL.left t' : ℕ) =
      (q' : ℕ) * ((n :: s).get ⟨d + 1, Nat.succ_lt_succ h⟩ * ((((n :: s).eraseIdx (d + 1)).insertIdx (d + 1) 1).drop (d + 1)).prod) + r' := by
    rw [Fin.val_cast, ht', h_q'r', hinnerL]
  have h_qₐrₐ'' : (Fin.cast hKR.left r : ℕ) = (qₐ : ℕ) * (s[d] * (((s.eraseIdx d).insertIdx d 1).drop d).prod) + rₐ := by
    rw [hr', h_qₐrₐ]
  have hflatL := GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q') (j := r') h_q'r''
    (fun i => Function.repeat
      (Function.splitAt
        (cast (congrArg (fun n => Fin n → α)
          (Prod.eq.ProdInsertIdx ((n :: s).eraseIdx (d + 1)) (d + 1)))
          ((exp (⟨X⟩ : NDArray α (n :: s))).sum (d + 1)).data)
        (d + 1) i)
      ((n :: s).get ⟨d + 1, Nat.succ_lt_succ h⟩))
  have hflatR := GetFlatten.eq.Get.of.Eq_AddMul.fun (i := qₐ) (j := rₐ) h_qₐrₐ''
    (fun i => Function.repeat
      (Function.splitAt
        (cast (congrArg (fun n => Fin n → α)
          (Prod.eq.ProdInsertIdx (s.eraseIdx d) d))
          ((exp (⟨cast (congrArg (fun m => Fin m → α)
            (rfl : ((n :: s).drop 1).prod = s.prod))
            (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ :
            NDArray α s)).sum d).data)
        d i)
      s[d])
  change
    (Function.flatten fun i =>
      Function.repeat
        (Function.splitAt
          (cast (congrArg (fun n => Fin n → α)
            (Prod.eq.ProdInsertIdx ((n :: s).eraseIdx (d + 1)) (d + 1)))
            ((exp (⟨X⟩ : NDArray α (n :: s))).sum (d + 1)).data)
          (d + 1) i)
        ((n :: s).get ⟨d + 1, Nat.succ_lt_succ h⟩))[Fin.cast hKL.left t'] =
    (Function.flatten fun i =>
      Function.repeat
        (Function.splitAt
          (cast (congrArg (fun n => Fin n → α)
            (Prod.eq.ProdInsertIdx (s.eraseIdx d) d))
            ((exp (⟨cast (congrArg (fun m => Fin m → α)
              (rfl : ((n :: s).drop 1).prod = s.prod))
              (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ :
              NDArray α s)).sum d).data)
          d i)
        s[d])[Fin.cast hKR.left r]
  erw [hflatL]
  erw [hflatR]
  have htakeSplitL :
    n * (((s.eraseIdx d).insertIdx d 1).take d).prod =
      ((((n :: s).eraseIdx (d + 1)).insertIdx (d + 1) 1).take (d + 1)).prod := by
    simp
  have htakeSplitR :
    (((s.eraseIdx d).insertIdx d 1).take d).prod =
      (((s.eraseIdx d).insertIdx d 1).take d).prod :=
    rfl
  let q'' : Fin ((((n :: s).eraseIdx (d + 1)).insertIdx (d + 1) 1).take (d + 1)).prod :=
    Fin.cast htakeSplitL q'
  change
    Function.repeat
      (Function.splitAt (cast (congrArg (fun n => Fin n → α)
        (Prod.eq.ProdInsertIdx ((n :: s).eraseIdx (d + 1)) (d + 1)))
        ((exp (⟨X⟩ : NDArray α (n :: s))).sum (d + 1)).data) (d + 1) q'')
      ((n :: s).get ⟨d + 1, Nat.succ_lt_succ h⟩) r' =
      Function.repeat
        (Function.splitAt (cast (congrArg (fun n => Fin n → α)
          (Prod.eq.ProdInsertIdx (s.eraseIdx d) d))
          ((exp (⟨cast (congrArg (fun m => Fin m → α)
            (rfl : ((n :: s).drop 1).prod = s.prod))
            (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ :
            NDArray α s)).sum d).data) d qₐ)
        s[d] rₐ
  erw [GetRepeat.eq.Get_Mod.fun]
  erw [GetRepeat.eq.Get_Mod.fun]
  unfold Function.splitAt
  erw [GetCast.eq.Get.of.Eq.fun (Prod.eq.ProdInsertIdx ((n :: s).eraseIdx (d + 1)) (d + 1))]
  erw [GetCast.eq.Get.of.Eq.fun (Prod.eq.ProdInsertIdx (s.eraseIdx d) d)]
  simp [ProdDropInsertIdxEraseIdx.eq.ProdDrop.of.GtLength h] at ⊢ h_rₐ h_q'_div h_r'_mod h_qₐ_div h_rₐ_mod
  rw [DataSum.eq.Sum_DataSelect.ndarray (s := n :: s) (d := ⟨d + 1, Nat.succ_lt_succ h⟩)]
  rw [DataSum.eq.Sum_DataSelect.ndarray (s := s) (d := ⟨d, h⟩)]
  have hdrop_pos' : 0 < (s.drop (d + 1)).prod := by
    apply Nat.pos_of_ne_zero
    intro hz
    have := r.isLt
    have : s.prod = 0 := by
      have := List.prod_take_mul_prod_drop s (d + 1)
      simp [hz] at this
      exact this.symm
    simp [this] at h_r
  have hprodL :
    ((n :: s).eraseIdx (d + 1)).prod =
      n * (s.take d).prod * (s.drop (d + 1)).prod := by
    simp [ProdEraseIdx.eq.MulProdS, Nat.mul_assoc]
  have hprodR :
    (s.eraseIdx d).prod = (s.take d).prod * (s.drop (d + 1)).prod :=
    ProdEraseIdx.eq.MulProdS s d
  have h_idxL :
    (q' : ℕ) * (s.drop (d + 1)).prod + (r' : ℕ) % (s.drop (d + 1)).prod <
      ((n :: s).eraseIdx (d + 1)).prod := by
    rw [hprodL]
    exact AddMul.lt.Mul.of.Lt.Lt h_q' (Nat.mod_lt _ hdrop_pos')
  have h_idxR :
    (qₐ : ℕ) * (s.drop (d + 1)).prod + (rₐ : ℕ) % (s.drop (d + 1)).prod <
      (s.eraseIdx d).prod := by
    rw [hprodR]
    exact AddMul.lt.Mul.of.Lt.Lt h_qₐ (Nat.mod_lt _ hdrop_pos')
  let iL : Fin ((n :: s).eraseIdx (d + 1)).prod :=
    ⟨(q' : ℕ) * (s.drop (d + 1)).prod + (r' : ℕ) % (s.drop (d + 1)).prod, h_idxL⟩
  let iR : Fin (s.eraseIdx d).prod :=
    ⟨(qₐ : ℕ) * (s.drop (d + 1)).prod + (rₐ : ℕ) % (s.drop (d + 1)).prod, h_idxR⟩
  have hsum :
    (∑ x, ((exp (⟨X⟩ : NDArray α (n :: s))).select ⟨d + 1, Nat.succ_lt_succ h⟩ x).data) iL =
      (∑ x, ((exp (⟨cast (congrArg (fun m => Fin m → α)
        (rfl : ((n :: s).drop 1).prod = s.prod))
        (X.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ : NDArray α s)).select
          ⟨d, h⟩ x).data) iR := by
    simp_rw [Finset.sum_apply]
    apply Sum.of.All_Eq.Eq (by simp)
    intro k
    exact ndarray_main_k (h := h) (X := X) (t := t) (q := q) (r := r) (q' := q') (r' := r') (rₐ := rₐ) (qₐ := qₐ) (k := k) h_q' h_qₐ h_q_div h_r_mod
      h_q'_div h_r'_mod h_qₐ_div h_rₐ_mod h_idxL h_idxR
  refine Eq.trans ?_ (Eq.trans hsum ?_)
  ·
    apply congrArg
    apply Fin.ext
    have hq'' : (q'' : ℕ) = q' := Fin.val_cast _ _
    simp [iL, hq'', Nat.mul_comm, Nat.add_comm]
    exact Fin.val_cast _ _
  ·
    apply congrArg
    apply Fin.ext
    simp [iR, Nat.mul_comm, Nat.add_comm]

@[path]
private lemma main
  [Exp α]
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : Tensor α (n :: s)) :
-- imply
  X.softmax (d + 1) = Tensor.OfVector (X.toVector.map (·.softmax d)) := by
-- proof
  obtain ⟨X⟩ := X
  unfold Tensor.softmax Tensor.OfVector
  simp
  apply Eq.of.EqDataS
  simp [DataDiv.eq.DivDataS]
  ext t
  have h_t := t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  simp
  repeat erw [GetDiv.eq.DivGetS.fin]
  unfold Tensor.toVector
  simp [DataExp.eq.ExpData]
  rw [GetCast.eq.Get.of.Eq.fin (by simp)]
  conv_rhs => erw [GetMap.eq.UFnGet.fin]
  conv_rhs => erw [DataDiv.eq.DivDataS]
  erw [GetDiv.eq.DivGetS.fin]
  conv_rhs =>
    erw [DataExp.eq.ExpData]
    erw [GetExp.eq.ExpGet.fin]
    rw [GetCast.eq.Get.of.Eq.fin (by simp)]
  erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  conv_lhs => erw [GetExp.eq.ExpGet.fin]
  simp [← h_qr]
  apply Div.of.Eq.left
  apply main_keep (X := X) (t := t) (q := q) (r := r) h h_qr

@[path]
private lemma ndarray
  [Exp α]
  {d : ℕ}
-- given
  (h : s.length > d)
  (X : NDArray α (n :: s)) :
-- imply
  X.softmax (d + 1) = NDArray.OfVector (fun i => (X.toVector i).softmax d) := by
-- proof
  unfold NDArray.softmax NDArray.OfVector
  apply congrArg NDArray.mk
  funext t
  have hprod : (n :: s).prod = n * s.prod := by simp
  have h_t' : (t : ℕ) < n * s.prod := by simpa [hprod] using t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t'
  have hspos : 0 < s.prod := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at h_t'
  have hmod : (t : ℕ) % s.prod = r := by
    rw [h_qr, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  have hdiv : (t : ℕ) / s.prod = q := by
    rw [h_qr, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hspos, Nat.div_eq_of_lt r.isLt,
      Nat.zero_add]
  have hYj (j : Fin s.prod) : ↑q * s.prod + ↑j < (n :: s).prod := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt))
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left j.isLt _
  let Y : NDArray α s :=
    ⟨fun j => X.data ⟨↑q * s.prod + ↑j, hYj j⟩⟩
  change (X.softmax (d + 1)).data t =
    (NDArray.OfVector (fun i : Fin n => (X.toVector i).softmax d)).data t
  simp only [NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Equiv.symm,
    Equiv.coe_fn_mk, Fin.divNat, Fin.modNat, List.tail_cons, hdiv, hmod, NDArray.toVector]
  change (X.softmax (d + 1)).data t = (Y.softmax d).data r
  unfold NDArray.softmax
  rw [DataDiv.eq.DivDataS.ndarray, DataDiv.eq.DivDataS.ndarray]
  change ((exp X).data[t] / ((exp X).sum (d + 1)).keepdim.data[t]) =
    ((exp Y).data[r] / ((exp Y).sum d).keepdim.data[r])
  have hnum : (exp X).data[t] = (exp Y).data[r] := by
    rw [DataExp.eq.ExpData.ndarray, DataExp.eq.ExpData.ndarray]
    change (exp X.data)[t] = (exp Y.data)[r]
    simp only [GetElem.getElem]
    apply congrArg
    apply Fin.ext
    exact h_qr
  have hdrop1 : ((n :: s).drop 1).prod = s.prod := rfl
  have hY :
    Y.data =
      cast (congrArg (fun m => Fin m → α) hdrop1)
        (X.data.splitAt (s := n :: s) 1 (Fin.cast (by simp) q)) := by
    funext j
    change X.data ⟨↑q * s.prod + ↑j, _⟩ =
      X.data.splitAt (s := n :: s) 1 (Fin.cast (by simp) q)
        (Fin.cast hdrop1.symm j)
    unfold Function.splitAt
    apply congrArg X.data
    apply Fin.ext
    simp [Nat.add_comm]
    rw [Nat.mul_comm]
    exact congrArg (s.prod * ·) (Fin.val_cast (by simp) q)
  have hden :
    ((exp X).sum (d + 1)).keepdim.data[t] = ((exp Y).sum d).keepdim.data[r] := by
    have hkeep := ndarray_main_keep (X := X.data) (t := ⟨t, h_t'⟩) (q := q) (r := r) h h_qr
    have hL :
      ((exp X).sum (d + 1)).keepdim.data[t] =
        ((exp (⟨X.data⟩ : NDArray α (n :: s))).sum (d + 1)).keepdim.data
          (Fin.cast (by simp [List.prod_cons]) ⟨t, h_t'⟩) := by
      simp only [GetElem.getElem]
      apply congrArg
      apply Fin.ext
      rfl
    have hR :
      ((exp Y).sum d).keepdim.data[r] =
        ((exp (⟨cast (congrArg (fun m => Fin m → α)
          (rfl : ((n :: s).drop 1).prod = s.prod))
          (X.data.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ :
            NDArray α s)).sum d).keepdim.data r := by
      simp only [GetElem.getElem]
      have hY' : Y = ⟨cast (congrArg (fun m => Fin m → α) hdrop1)
          (X.data.splitAt (s := n :: s) 1 (Fin.cast (by simp) q))⟩ :=
        congrArg NDArray.mk hY
      rw [hY']
    rw [hL, hR, hkeep]
  rw [hnum, hden]


-- created on 2025-11-29
-- updated on 2026-12-28
