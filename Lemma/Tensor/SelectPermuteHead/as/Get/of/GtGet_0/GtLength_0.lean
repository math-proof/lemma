import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.EraseIdxAppend.eq.AppendEraseIdx.of.GtLength
import Lemma.List.EraseIdxRotate.eq.Append_EraseIdxTake.of.LeLength_Add.GeLength
import Lemma.List.GetRotate.eq.Get_0.of.Gt_0.GeLength
import Lemma.List.Get_0.dvd.Prod.GtLength_0
import Lemma.List.Prod.eq.MulProdTail_Get_0.GtLength_0
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.ProdTail.eq.DivProd_Get_0.GtGet_0.GtLength_0
import Lemma.List.TakeRotate.eq.Tail
import Lemma.Nat.EqDivAddMul.Lt
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.SEqPermuteHeadS.of.Eq
import Lemma.Tensor.SEqPermuteHead_1
import Lemma.Tensor.SEqSelectS.of.SEq.Val.Val
import Lemma.Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0
open Bool Fin Finset List Nat Tensor Vector Set
set_option maxHeartbeats 400000


@[path]
private lemma main
  {s : List ℕ}
  {k : ℕ}
-- given
  (h_s : s.length > 0)
  (h_k : k < s[0])
  (X : Tensor α s) :
-- imply
  have h_s_length : s.length - 1 < (s.rotate 1).length := by rw [List.length_rotate]; omega
  have h_rotate : (s.rotate 1)[s.length - 1] = s[0] := by rw [GetRotate.eq.Get_0.of.Gt_0.GeLength (by omega) (by omega)]
  have h_k_rotate : k < (s.rotate 1)[s.length - 1] := by rwa [h_rotate]
  (X.permuteHead s.length).select ⟨s.length - 1, by simpa⟩ ⟨k, by grind⟩ ≃ X.get ⟨k, by rwa [← Length.eq.Get_0.of.GtLength_0 (by omega) X] at h_k⟩ := by
-- proof
  if h_s : s.length = 1 then
    simp
    symm
    apply SEq.trans (Get.as.Select_0.of.GtGet_0.GtLength_0 (by omega) h_k X)
    apply SEqSelectS.of.SEq.Val.Val
    ·
      grind
    ·
      simp
    ·
      symm
      apply SEq.trans (SEqPermuteHeadS.of.Eq X h_s)
      apply SEqPermuteHead_1
  else
    have h_s : s.length > 1 := by omega
    intro h_s_length h_rotate h_k_rotate
    have := h_s_length
    unfold permuteHead
    simp
    apply SEq.of.SEqDataS.Eq
    ·
      rw [EraseIdxAppend.eq.AppendEraseIdx.of.GtLength (by simpa)]
      simp
      rw [EraseIdxRotate.eq.Append_EraseIdxTake.of.LeLength_Add.GeLength (by simpa) (by omega)]
      simp
      right
      constructor
      repeat grind
    ·
      rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨k, h_k⟩) (by omega)]
      ·
        have h_length_slice := LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k_rotate
        simp at h_length_slice
        have h_EqAddSub := EqAddSub.of.Ge (show s.length ≥ 1 by omega)
        rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          simp [h_length_slice]
          grind
        ·
          simp
        ·
          apply SEq.of.All_EqGetS.Eq.fin
          ·
            intro t
            have h_t := t.isLt
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
            let ⟨h_q_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
            have h_s_drop : (s.rotate 1).drop (s.length - 1 + 1) = [] := by simp [h_EqAddSub]
            have h_r := r.isLt
            simp [h_s_drop] at h_q_div h_r
            have h_q := q.isLt
            simp at h_q
            rw [h_length_slice] at h_q
            rw [TakeRotate.eq.Tail] at h_q
            rw [ProdTail.eq.DivProd_Get_0.GtGet_0.GtLength_0 (by grind) (by grind)] at h_q
            simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
            rw [GetGetSlice.eq.Get.of.GtGet.GtLength]
            ·
              repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
              rw [GetCast.eq.Get.of.Eq.fin (by simp)]
              simp
              have h_lt : (↑q * s[(s.length - 1 + 1) % s.length]'(by grind) + k) * ((s.rotate 1).drop (s.length - 1 + 1)).prod + ↑r < ((s.take s.length).rotate 1).prod * (s.drop s.length).prod := by
                simp [h_r, h_s_drop]
                rw [ProdRotate.eq.Prod]
                simp [h_EqAddSub]
                apply LtAddMul.of.Lt.Lt_Div.Dvd _ h_q h_k
                apply Get_0.dvd.Prod.GtLength_0
              let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              have h_q' := q'.isLt
              simp [ProdRotate.eq.Prod] at h_q'
              have h_r' := r'.isLt
              simp at h_r'
              let ⟨h_q'_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
              unfold Tensor.rotate
              simp
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                have h_s_mod : 1 % s.length = 1 := EqMod.of.Lt h_s
                have h_q' : q' < ((s.take s.length).drop (1 % (s.take s.length).length)).prod * ((s.take s.length).take (1 % (s.take s.length).length)).prod := by
                  simp [h_s_mod]
                  rw [ProdTake_1.eq.Get_0.GtLength_0 (by omega)]
                  rwa [← Prod.eq.MulProdTail_Get_0.GtLength_0]
                let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
                let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                simp at h_q'_div h_qₐ_div h_rₐ_mod
                simp [h_r, h_s_drop, h_q_div] at h_q'_div
                simp [h_q'_div] at h_qₐ_div h_rₐ_mod
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
                rw [GetTranspose.eq.Get.fin]
                repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                apply congrArg
                simp [h_r']
                simp [h_qₐ_div, h_rₐ_mod]
                rw [h_s_mod]
                rw [ProdTake_1.eq.Get_0.GtLength_0 (by omega)]
                simp [h_EqAddSub]
                simp [EqMod.of.Lt h_k]
                apply EqDivAddMul.Lt h_k
              ·
                simp
                rw [ProdRotate.eq.Prod]
                rw [← Prod.eq.MulProdS.comm]
            ·
              simpa [h_EqAddSub]
          ·
            simp [h_length_slice]
            rw [EqDrop.LeLength (by grind [List.length_rotate])]
            simp [TakeRotate.eq.Tail]

@[path]
private lemma ndarray
  {s : List ℕ}
  {k : ℕ}
-- given
  (h_s : s.length > 0)
  (h_k : k < s[0])
  (X : NDArray α s) :
-- imply
  have : s.length - 1 < (s.rotate 1).length := by rw [List.length_rotate]; omega
  have h_rotate : (s.rotate 1)[s.length - 1] = s[0] := by rw [GetRotate.eq.Get_0.of.Gt_0.GeLength (by omega) (by omega)]
  have h_k_rotate : k < (s.rotate 1)[s.length - 1] := by rwa [h_rotate]
  (X.permuteHead s.length).select ⟨s.length - 1, by simpa⟩ ⟨k, by grind⟩ ≃ X.get ⟨k, by rwa [← Length.eq.Get_0.of.GtLength_0.ndarray (by omega) X] at h_k⟩ := by
-- proof
  if h_s : s.length = 1 then
    simp
    symm
    apply SEq.trans ((Select_0.as.Get.of.GtGet_0.GtLength_0.ndarray (by omega) h_k X).symm)
    apply SEqSelectS.of.SEq.Val.Val.ndarray
    ·
      grind
    ·
      simp
    ·
      change SEq _ _
      symm
      apply SEq.trans (SEqPermuteHeadS.of.Eq.ndarray X h_s)
      apply SEqPermuteHead_1.ndarray
  else
    have h_s : s.length > 1 := by omega
    intro h_s_length h_rotate h_k_rotate
    unfold NDArray.permuteHead
    simp
    have h_shape : ((s.take s.length).rotate 1 ++ s.drop s.length).eraseIdx (s.length - 1) = s.tail := by
      rw [EraseIdxAppend.eq.AppendEraseIdx.of.GtLength (by simpa)]
      simp
      rw [EraseIdxRotate.eq.Append_EraseIdxTake.of.LeLength_Add.GeLength (by simpa) (by omega)]
      simp
      right
      constructor
      repeat grind
    apply SEq.of.SEqDataS.Eq.ndarray h_shape
    have h_length_slice := LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k_rotate
    simp at h_length_slice
    have h_EqAddSub := EqAddSub.of.Ge (show s.length ≥ 1 by omega)
    have h_n : (((s.take s.length).rotate 1 ++ s.drop s.length).eraseIdx (s.length - 1)).prod = s.tail.prod := by
      simpa using congrArg List.prod (by simpa using h_shape)
    apply SEq.of.All_EqGetS.Eq.fun (h_n := h_n)
    intro t
    have h_sel :
      (⟨k, (((s.take s.length).rotate 1 ++ s.drop s.length).take (s.length - 1 + 1)).prod,
        ((s.take s.length).rotate 1 ++ s.drop s.length).get ⟨s.length - 1, by simp; omega⟩⟩ : Slice).length
        (((s.take s.length).rotate 1 ++ s.drop s.length).take (s.length - 1 + 1)).prod *
        (((s.take s.length).rotate 1 ++ s.drop s.length).drop (s.length - 1 + 1)).prod =
      (((s.take s.length).rotate 1 ++ s.drop s.length).eraseIdx (s.length - 1)).prod := by
      apply List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp
      simpa using h_k_rotate
    simp only [NDArray.select, GetElem.fin]
    rw [GetCast.eq.Get.of.Eq.fun h_sel]
    let t' := Fin.cast h_sel.symm t
    have h_t := t'.isLt
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
    let ⟨h_q_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
    let v := Function.getSliceFin
      (Function.splitAt (cast (by rw [List.prod_append])
        (Function.flatten (NDArray.rotate
          (⟨Function.splitAt X.data s.length⟩ :
            NDArray (Fin (s.drop s.length).prod → α) (s.take s.length)) 1).data))
        (s.length - 1 + 1))
      ⟨↑k, ↑(((s.take s.length).rotate 1 ++ s.drop s.length).take (s.length - 1 + 1)).prod,
        ↑(((s.take s.length).rotate 1 ++ s.drop s.length)[s.length - 1]'(by simp; omega))⟩
    change Function.flatten v t' = _
    have hflat := GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) (h_t := h_qr) v
    simp only [GetElem.getElem] at hflat
    rw [hflat]
    change v[q][r] = _
    rw [GetGetSlice.eq.Get.of.GtGet.GtLength.fun]
    ·
      simp only [GetElem.fin]
      simp only [Function.splitAt]
      rw [GetCast.eq.Get.of.Eq.fun]
      ·
        have h_q := q.isLt
        simp at h_q
        rw [h_length_slice] at h_q
        rw [TakeRotate.eq.Tail] at h_q
        rw [ProdTail.eq.DivProd_Get_0.GtGet_0.GtLength_0 (by grind) (by grind)] at h_q
        have h_s_drop : (s.rotate 1).drop (s.length - 1 + 1) = [] := by simp [h_EqAddSub]
        have h_r := r.isLt
        simp [h_s_drop] at h_r
        have h_s_drop' : (s.rotate 1).drop s.length = [] := by simp
        let val := ↑r + (((s.take s.length).rotate 1 ++ s.drop s.length).drop (s.length - 1 + 1)).prod * (↑q * ((s.take s.length).rotate 1 ++ s.drop s.length)[s.length - 1]'(by simp; omega) + k)
        have h_lt : val < ((s.take s.length).rotate 1).prod * (s.drop s.length).prod := by
          simp [val, h_r, h_s_drop', h_rotate, h_EqAddSub]
          rw [ProdRotate.eq.Prod]
          apply LtAddMul.of.Lt.Lt_Div.Dvd _ h_q h_k
          apply Get_0.dvd.Prod.GtLength_0
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
        have h_q' := q'.isLt
        simp [ProdRotate.eq.Prod] at h_q'
        have h_r' := r'.isLt
        simp at h_r'
        let ⟨h_q'_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        change (Function.flatten (NDArray.rotate
            (⟨Function.splitAt X.data s.length⟩ :
              NDArray (Fin (s.drop s.length).prod → α) (s.take s.length)) 1).data)[val]'h_lt = _
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fun h_q'r']
        unfold NDArray.rotate
        simp
        rw [GetCast.eq.Get.of.Eq.fun]
        ·
          have h_s_mod : 1 % s.length = 1 := EqMod.of.Lt h_s
          have h_q'_lt : q' < ((s.take s.length).drop (1 % (s.take s.length).length)).prod * ((s.take s.length).take (1 % (s.take s.length).length)).prod := by
            simp [h_s_mod]
            rw [ProdTake_1.eq.Get_0.GtLength_0 (by omega)]
            rwa [← Prod.eq.MulProdTail_Get_0.GtLength_0]
          let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q'_lt
          let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
          simp at h_q'_div h_qₐ_div h_rₐ_mod
          simp [val, h_r, h_q_div, h_EqAddSub] at h_q'_div
          simp [h_q'_div] at h_qₐ_div h_rₐ_mod
          change ((Function.flatten
            (Function.transpose (Function.splitAt (Function.splitAt X.data s.length)
              (1 % (s.take s.length).length))))[q'.val]'h_q'_lt) r' = _
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fun h_qₐrₐ]
          simp only [GetElem.fin]
          change Matrix.transpose (Function.splitAt (Function.splitAt X.data s.length)
            (1 % (s.take s.length).length)) qₐ rₐ r' = _
          rw [GetTranspose.eq.Get.fun]
          simp only [Function.splitAt]
          cases s with
          | nil => simp at h_s
          | cons n rest =>
            simp only [NDArray.get]
            simp
            simp [Nat.mod_eq_of_lt (by omega : 1 < rest.length + 1)]
            apply congrArg
            simp
            simp [h_r', h_qₐ_div, h_rₐ_mod,
              Nat.mod_eq_of_lt (by omega : 1 < rest.length + 1)]
            apply Fin.ext
            change (↑t' * n + k) / n + rest.prod * (k % n) = k * rest.prod + ↑t'
            have h_k' : k < n := h_k
            rw [EqMod.of.Lt h_k']
            rw [EqDivAddMul.Lt h_k']
            ring
        ·
          rw [ProdRotate.eq.Prod]
          rw [← Prod.eq.MulProdS.comm]
      · simp
    · simpa using h_k_rotate


-- created on 2026-04-09
-- updated on 2027-01-01
