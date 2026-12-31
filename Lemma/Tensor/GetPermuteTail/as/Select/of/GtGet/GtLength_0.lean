import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.DropLast.dvd.Prod
import Lemma.List.Get.dvd.Prod.of.GtLength
import Lemma.List.ProdDrop_SubLength_1.eq.Get_SubLength_1.GtLength_0
import Lemma.List.ProdDropLast.eq.DivProd_Get_SubLength_1.GtGet_SubLength_10.GtLength_0
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.TailRotate.eq.DropLast.of.GtLength_0
import Lemma.Nat.DivMod_Mul.eq.ModDiv
import Lemma.Nat.EqDivAddMul.of.Lt
import Lemma.Nat.EqDiv_Div.of.Ne_0.Dvd
import Lemma.Nat.Mul.ne.Zero.of.Ne_0.Ne_0
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.LengthPermuteTail.eq.Get.of.GtLength_0
import Lemma.Tensor.SEqGetS.of.SEq.GtLength
import Lemma.Tensor.SEqPermuteTailS.of.Eq
import Lemma.Tensor.SEqPermuteTail_1
import Lemma.Tensor.SEqSelectS.of.Eq.Val
import Lemma.Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0
open Bool Fin Finset List Nat Tensor Vector Set


/--
attribute generated:
- [path](?lemma=Tensor.GetPermuteTail.as.Select.of.GtGet.GtLength_0)
- [cast](?lemma=Tensor.GetPermuteTail.eq.Cast_Select.of.GtGet.GtLength_0)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {k : ℕ}
-- given
  (h_s : s.length > 0)
  (h_k : k < s[s.length - 1])
  (X : Tensor α s) :
-- imply
  (X.permuteTail s.length).get ⟨k, by rwa [LengthPermuteTail.eq.Get.of.GtLength_0 h_s]⟩ ≃ X.select ⟨s.length - 1, by grind⟩ ⟨k, by grind⟩ := by
-- proof
  if h_s : s.length = 1 then
    simp
    symm
    apply SEq.trans (SEqSelectS.of.Eq.Val (show ⟨s.length - 1, by grind⟩ = ⟨0, by grind⟩ by grind) (by rfl) (X := X) (i := ⟨k, by grind⟩) (i' := ⟨k, by grind⟩))
    apply SEq.trans (Select_0.as.Get.of.GtGet_0.GtLength_0 (by omega) (show k < s[0] by grind) X)
    apply SEqGetS.of.SEq.GtLength.fin
    symm
    apply SEq.trans (SEqPermuteTailS.of.Eq X h_s)
    apply SEqPermuteTail_1
  else
    have h_s : s.length > 1 := by omega
    unfold permuteTail
    simp
    apply SEq.of.SEqDataS.Eq
    ·
      simp
      rw [TailRotate.eq.DropLast.of.GtLength_0 (by omega)]
    ·
      rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨k, by simpa using h_k⟩) (by grind [List.length_rotate])]
      ·
        rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          simp
        ·
          simp
          rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k]
          simp [EqAddSub.of.Ge (show s.length ≥ 1 by omega)]
          rw [DropLast.eq.Take_SubLength_1]
        ·
          apply SEq.of.All_EqGetS.Eq.fin
          ·
            intro t
            have h_t := t.isLt
            simp at h_t
            rw [TailRotate.eq.Take.of.GtLength_0 (by omega)] at h_t
            simp
            have h_t : t < (⟨↑k, ↑(s.take (s.length - 1 + 1)).prod, ↑s[s.length - 1]⟩ : Slice).length (s.take (s.length - 1 + 1)).prod * (s.drop (s.length - 1 + 1)).prod := by
              simp
              rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k]
              simpa [EqAddSub.of.Ge (show s.length ≥ 1 by omega)]
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
            let ⟨h_q_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
            have h_s_drop : s.drop (s.length - 1 + 1) = [] := by
              simp [EqAddSub.of.Ge (show s.length ≥ 1 by omega)]
            have h_r := r.isLt
            simp [h_s_drop] at h_q_div h_r
            have h_q := q.isLt
            simp at h_q
            rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k] at h_q
            rw [Take_SubLength_1.eq.DropLast] at h_q
            simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
            rw [GetGetSlice.eq.Get.of.GtGet.GtLength]
            ·
              repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
              rw [GetCast.eq.Get.of.Eq.fin (by simp)]
              simp
              have h_lt : k * (s.rotate (s.length - 1)).tail.prod + ↑t < (s.take (s.length - s.length)).prod * ((s.drop (s.length - s.length)).rotate (s.length ⊓ s.length - 1)).prod := by
                simp
                rw [ProdRotate.eq.Prod]
                rw [TailRotate.eq.DropLast.of.GtLength_0 (by omega)]
                apply LtAddMul.of.Lt.Lt_Div.Dvd
                ·
                  apply DropLast.dvd.Prod
                ·
                  rw [ProdDropLast.eq.DivProd_Get_SubLength_1.GtGet_SubLength_10.GtLength_0 (by grind) (by grind)]
                  rwa [EqDiv_Div.of.Ne_0.Dvd]
                  ·
                    apply Get.dvd.Prod.of.GtLength
                  ·
                    rw [Prod.eq.MulProdDropLast_Get_SubLength_1.GtLength_0 (by grind)]
                    apply Mul.ne.Zero.of.Ne_0.Ne_0
                    repeat grind
                ·
                  grind
              let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              have h_q' := q'.isLt
              simp at h_q'
              have h_r' := r'.isLt
              simp [ProdRotate.eq.Prod] at h_r'
              let ⟨_, h_r'_div⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
              unfold Tensor.rotate
              simp
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                have h_r' : r' < ((s.drop (s.length - s.length)).drop ((s.length ⊓ s.length - 1) % (s.drop (s.length - s.length)).length)).prod * ((s.drop (s.length - s.length)).take ((s.length ⊓ s.length - 1) % (s.drop (s.length - s.length)).length)).prod := by
                  rw [Prod.eq.MulProdS.comm s (s.length - 1)] at h_r'
                  simpa using h_r'
                let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
                let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                rw [TailRotate.eq.DropLast.of.GtLength_0 (by grind)] at h_r'_div
                simp [ProdRotate.eq.Prod] at h_r'_div
                simp [Take_SubLength_1.eq.DropLast] at h_qₐ_div h_rₐ_mod
                simp [h_r'_div] at h_qₐ_div h_rₐ_mod
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
                rw [GetTranspose.eq.Get.fin]
                repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                apply congrArg
                simp [h_q', h_r]
                simp [h_qₐ_div, h_rₐ_mod, h_q_div]
                simp [EqAddSub.of.Ge (show s.length ≥ 1 by omega)]
                rw [ProdDrop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]
                rw [Prod.eq.MulProdDropLast_Get_SubLength_1.GtLength_0 (by grind) (s := s)]
                simp [DivMod_Mul.eq.ModDiv]
                rw [EqDivAddMul.of.Lt (by grind)]
                repeat rw [EqMod.of.Lt (by grind)]
              ·
                simp
                rw [ProdRotate.eq.Prod]
                rw [Prod.eq.MulProdS.comm s (s.length - 1)]
            ·
              simpa
          ·
            simp
            rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k]
            rw [EqDrop.LeLength (by grind)]
            simp
            rw [TailRotate.eq.DropLast.of.GtLength_0 (by omega)]
            rw [DropLast.eq.Take_SubLength_1]

@[path, cast]
private lemma ndarray
  {s : List ℕ}
  {k : ℕ}
-- given
  (h_s : s.length > 0)
  (h_k : k < s[s.length - 1])
  (X : NDArray α s) :
-- imply
  (X.permuteTail s.length).get ⟨k, by rwa [LengthPermuteTail.eq.Get.of.GtLength_0.ndarray h_s]⟩ ≃ X.select ⟨s.length - 1, by grind⟩ ⟨k, by grind⟩ := by
-- proof
  if h_s : s.length = 1 then
    simp
    symm
    apply SEq.trans (SEqSelectS.of.Eq.Val.ndarray (show ⟨s.length - 1, by grind⟩ = ⟨0, by grind⟩ by grind) (by rfl) (X := X) (i := ⟨k, by grind⟩) (i' := ⟨k, by grind⟩))
    apply SEq.trans (Select_0.as.Get.of.GtGet_0.GtLength_0.ndarray (by omega) (show k < s[0] by grind) X)
    apply SEqGetS.of.SEq.GtLength.ndarray
    symm
    apply SEq.trans (SEqPermuteTailS.of.Eq.ndarray X h_s)
    apply SEqPermuteTail_1.ndarray
  else
    have h_s : s.length > 1 := by omega
    apply SEq.of.SEqDataS.Eq.ndarray
    ·
      simp
      rw [TailRotate.eq.DropLast.of.GtLength_0 (by omega)]
    ·
      have h_split := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray (X := X.permuteTail s.length) (i := ⟨k, by simp; exact h_k⟩) (by grind [List.length_rotate])
      simp only [GetElem.getElem] at h_split
      rw [SEq.cast.comm (V := fun n => Fin n → α) h_split]
      have h_sel := DataSelect.as.FlattenGetSliceSplitAtData.ndarray (X := X) (d := ⟨s.length - 1, by grind⟩) (i := ⟨k, by grind⟩)
      simp only [GetElem.getElem] at h_sel
      rw [SEq.cast.comm (V := fun n => Fin n → α) h_sel]
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      ·
        simp
      ·
        simp
        rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k]
        simp [EqAddSub.of.Ge (show s.length ≥ 1 by omega)]
        rw [DropLast.eq.Take_SubLength_1]
      ·
        have h_n : ((s.take (s.length - s.length) ++ (s.drop (s.length - s.length)).rotate (s.length ⊓ s.length - 1)).drop 1).prod =
          (⟨↑k, ↑(s.take (s.length - 1 + 1)).prod, ↑s[s.length - 1]⟩ : Slice).length (s.take (s.length - 1 + 1)).prod * (s.drop (s.length - 1 + 1)).prod := by
          simp
          rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k]
          rw [EqDrop.LeLength (by grind)]
          simp
          rw [TailRotate.eq.DropLast.of.GtLength_0 (by omega)]
          rw [DropLast.eq.Take_SubLength_1]
        apply SEq.of.All_EqGetS.Eq.fun h_n
        ·
          intro t
          have flatten_at : ∀ {β : Type _} {m n : ℕ} (v : Fin m → Fin n → β) (idx : Fin (m * n))
            (qq : Fin m) (rr : Fin n) (hh : idx.val = qq.val * n + rr.val),
            Function.flatten v idx = v qq rr := by
            intro β m n v idx qq rr hh
            have h_k : idx = finProdFinEquiv (qq, rr) := by
              apply Fin.ext
              simp [hh, Nat.mul_comm, Nat.add_comm]
            simp [h_k, Function.flatten, Equiv.symm_apply_apply]
          have hcastEval {β : Type _} {m p : ℕ} (h : m = p) (v : Fin m → β) (j : Fin p) :=
            GetCast.eq.Get.of.Eq.fun h v j
          have split_apply : ∀ {β : Type _} {S : List ℕ} {dd : ℕ} (v : Fin S.prod → β)
            (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
            Function.splitAt v dd ii jj =
              v ⟨ii.val * (S.drop dd).prod + jj.val,
                by rw [← List.prod_take_mul_prod_drop S dd]; exact AddMul.lt.Mul ii jj⟩ := by
            intro β S dd v ii jj
            exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
          have h_t := t.isLt
          simp at h_t
          rw [TailRotate.eq.Take.of.GtLength_0 (by omega)] at h_t
          simp
          have h_t : t < (⟨↑k, ↑(s.take (s.length - 1 + 1)).prod, ↑s[s.length - 1]⟩ : Slice).length (s.take (s.length - 1 + 1)).prod * (s.drop (s.length - 1 + 1)).prod := by
            simp
            rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k]
            simpa [EqAddSub.of.Ge (show s.length ≥ 1 by omega)]
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
          let ⟨h_q_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
          have h_s_drop : s.drop (s.length - 1 + 1) = [] := by
            simp [EqAddSub.of.Ge (show s.length ≥ 1 by omega)]
          have h_r := r.isLt
          simp [h_s_drop] at h_q_div h_r
          have h_q := q.isLt
          simp at h_q
          rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength _ h_k] at h_q
          rw [Take_SubLength_1.eq.DropLast] at h_q
          let t' := Fin.cast h_n t
          let v := Function.getSliceFin (Function.splitAt X.data (s.length - 1 + 1))
            ⟨↑k, ↑(s.take (s.length - 1 + 1)).prod, ↑s[s.length - 1]⟩
          change Function.splitAt (X.permuteTail s.length).data 1 ⟨k, _⟩ t = Function.flatten v t'
          have h_qr' : ↑t' = ↑q * (s.drop (s.length - 1 + 1)).prod + ↑r := by
            simpa [t'] using h_qr
          have hflat := GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) (h_t := h_qr') v
          simp only [GetElem.getElem] at hflat
          have hflat' : Function.flatten v t' = v[q][r] := by
            simpa using hflat
          rw [hflat']
          rw [GetGetSlice.eq.Get.of.GtGet.GtLength.fun (d := s.length - 1) (j := k) (by omega) h_k]
          simp only [Function.splitAt, GetElem.getElem]
          have h_lt : k * (s.rotate (s.length - 1)).tail.prod + ↑t < (s.take (s.length - s.length)).prod * ((s.drop (s.length - s.length)).rotate (s.length ⊓ s.length - 1)).prod := by
            simp
            rw [ProdRotate.eq.Prod]
            rw [TailRotate.eq.DropLast.of.GtLength_0 (by omega)]
            apply LtAddMul.of.Lt.Lt_Div.Dvd
            ·
              apply DropLast.dvd.Prod
            ·
              rw [ProdDropLast.eq.DivProd_Get_SubLength_1.GtGet_SubLength_10.GtLength_0 (by grind) (by grind)]
              rwa [EqDiv_Div.of.Ne_0.Dvd]
              ·
                apply Get.dvd.Prod.of.GtLength
              ·
                rw [Prod.eq.MulProdDropLast_Get_SubLength_1.GtLength_0 (by grind)]
                apply Mul.ne.Zero.of.Ne_0.Ne_0
                repeat grind
            ·
              grind
          let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
          have h_q' := q'.isLt
          simp at h_q'
          have h_r' := r'.isLt
          simp [ProdRotate.eq.Prod] at h_r'
          let ⟨_, h_r'_div⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
          unfold NDArray.permuteTail Function.map
          dsimp only
          rw [GetCast.eq.Get.of.Eq.fun]
          ·
            simp only [Nat.sub_self, List.take_zero, List.drop_zero, inf_idem, List.nil_append]
            rw [flatten_at (qq := q') (rr := r') (hh := by
              simpa [Nat.sub_self, List.take_zero, List.drop_zero, inf_idem, List.nil_append, Nat.add_comm, Nat.mul_comm] using h_q'r')]
            have hq'0 : q' = ⟨0, by simp [List.take_zero]⟩ := by
              apply Fin.ext
              have := q'.isLt
              simp [List.take_zero] at this
              omega
            subst q'
            unfold NDArray.rotate
            dsimp
            rw [hcastEval (by rw [Eq.symm (Rotate.eq.AppendDrop__Take (s.drop (s.length - s.length)) (s.length ⊓ s.length - 1))])]
            rw [hcastEval (by simp)]
            have h_r' : r' < ((s.drop (s.length - s.length)).drop ((s.length ⊓ s.length - 1) % (s.drop (s.length - s.length)).length)).prod * ((s.drop (s.length - s.length)).take ((s.length ⊓ s.length - 1) % (s.drop (s.length - s.length)).length)).prod := by
              rw [Prod.eq.MulProdS.comm s (s.length - 1)] at h_r'
              simpa using h_r'
            let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
            let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
            rw [TailRotate.eq.DropLast.of.GtLength_0 (by grind)] at h_r'_div
            simp [ProdRotate.eq.Prod] at h_r'_div
            simp [Take_SubLength_1.eq.DropLast] at h_qₐ_div h_rₐ_mod
            simp [h_r'_div] at h_qₐ_div h_rₐ_mod
            rw [flatten_at (qq := qₐ) (rr := rₐ) (hh := by simpa using h_qₐrₐ)]
            simp only [Function.transpose]
            rw [split_apply]
            rw [split_apply]
            apply congrArg X.data
            apply Fin.ext
            simp [h_r]
            simp [h_qₐ_div, h_rₐ_mod, h_q_div]
            simp [EqAddSub.of.Ge (show s.length ≥ 1 by omega)]
            rw [ProdDrop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]
            rw [Prod.eq.MulProdDropLast_Get_SubLength_1.GtLength_0 (by grind) (s := s)]
            simp [DivMod_Mul.eq.ModDiv]
            rw [EqDivAddMul.of.Lt (by grind)]
            repeat rw [EqMod.of.Lt (by grind)]
          · simp


-- created on 2026-04-08
-- updated on 2026-12-20
