import Lemma.Tensor.Select.as.OfVectorMapToVector.of.GtVal_0
import Lemma.Tensor.DataCast.eq.Cast_Data.of.Eq
import Lemma.List.GetRotate.eq.Ite.of.GeLength.GtLength
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.EraseIdxTail.eq.Drop_2
import Lemma.List.Get_0.dvd.ProdTakeEraseIdx.of.Gt_0.Gt_0.GtLength_1
import Lemma.List.LengthEraseIdx.ge.SubLength_1
import Lemma.List.Prod.eq.Mul_ProdEraseIdx.of.GtLength
import Lemma.List.ProdEraseIdx.eq.MulProdS.of.Lt
import Lemma.List.ProdProd.dvd.ProdEraseIdx.of.Gt
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.ProdTakeEraseIdx.eq.MulProdTakeDrop_2.of.Gt_0.GtLength_0
import Lemma.List.ProdTakeEraseIdx_1.eq.Get_0.of.GtLength_0
import Lemma.List.TailPermute.eq.PermuteEraseIdx.of.GtLength_1
import Lemma.List.TailRotateTake.eq.RotateTakeEraseIdx.of.GtLength_1
import Lemma.List.TailTakeEraseIdx.eq.TakeDrop.of.Gt_0
import Lemma.Nat.EqMin.of.Ge
import Lemma.Nat.Mod.le.Max
import Lemma.Nat.ModAdd.eq.Mod.of.Dvd
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0
import Lemma.Tensor.LengthPermuteHead.eq.Get_1.of.GtLength_1.Gt_1
import Lemma.Vector.GetTranspose.eq.Get
open Bool List Nat Tensor Vector Fin Set
set_option maxHeartbeats 250000


@[path]
private lemma main
  [NeZero d]
  {s : List ℕ}
  {k : ℕ}
-- given
  (h : s.length > 1)
  (h_k : k < s[1])
  (X : Tensor α s) :
-- imply
  (X.permuteHead (d + 1)).get ⟨k, by rwa [LengthPermuteHead.eq.Get_1.of.GtLength_1.Gt_1 (by linarith [NeZero.pos d]) h]⟩ ≃ (X.select ⟨1, by grind⟩ ⟨k, h_k⟩).permuteHead d := by
-- proof
  have h_d := NeZero.pos d
  unfold permuteHead
  simp
  apply SEq.of.SEqDataS.Eq
  ·
    rw [TailAppend.eq.AppendTail.of.GtLength_0]
    ·
      rw [DropEraseIdx.eq.Drop.of.Le (by omega)]
      simp
      apply TailRotateTake.eq.RotateTakeEraseIdx.of.GtLength_1 h
    ·
      simp
      omega
  ·
    simp
    have h_len : ((s.take (d + 1)).rotate 1 ++ s.drop (d + 1)).length > 0 := by
      simp
      omega
    have h_idx : k < ((s.take (d + 1)).rotate 1 ++ s.drop (d + 1))[0]'h_len := by
      rw [GetAppend.eq.Get.of.GtLength]
      ·
        rw [GetRotate.eq.Ite.of.GeLength.GtLength]
        ·
          simp
          split_ifs
          ·
            assumption
          ·
            omega
        repeat grind
      ·
        simp
        omega
    rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (h := h_len) (i := ⟨k, h_idx⟩)]
    ·
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      ·
        simp
      ·
        rw [MulProdS.eq.ProdAppend]
      ·
        simp
        apply SEq.of.All_EqGetS.Eq
        ·
          intro t
          have h_t := t.isLt
          simp only [GetElem.getElem]
          rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp [GetCast.eq.Get.of.Eq.fin]
          simp at h_t
          simp [TailAppend.eq.AppendTail.of.GtLength_0 (show ((s.take (d + 1)).rotate 1).length > 0 by simp; omega)] at h_t ⊢
          simp [TailRotateTake.eq.RotateTakeEraseIdx.of.GtLength_1 h] at h_t ⊢
          simp [ProdRotate.eq.Prod]
          simp only [← DropEraseIdx.eq.Drop.of.Le (i := 1) (j := d) (by omega)] at h_t ⊢
          simp
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
          have h_q := q.isLt
          have h_r := r.isLt
          simp [ProdRotate.eq.Prod] at h_t
          let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
          have h_lt : k * (s.eraseIdx 1).prod + ↑t < ((s.take (d + 1)).rotate 1).prod * (s.drop (d + 1)).prod := by
            simp [ProdRotate.eq.Prod]
            rw [Prod.eq.Mul_ProdEraseIdx.of.GtLength h]
            exact AddMul.lt.Mul.of.Lt.Lt h_k h_t
          let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
          have h_q' := q'.isLt
          simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_q' h_q
          let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
          repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
          unfold Tensor.rotate
          simp
          repeat rw [GetCast.eq.Get.of.Eq.fin]
          let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q
          let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
          have h_qₐ := qₐ.isLt
          have h_rₐ := rₐ.isLt
          simp at h_qₐ h_rₐ
          let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
          let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
          have h_qₑ := qₑ.isLt
          have h_rₑ := rₑ.isLt
          repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
          repeat rw [GetTranspose.eq.Get.fin]
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          rw [Select.eq.Cast_OfVectorMapToVector.of.GtVal_0 (by grind)]
          simp
          rw [DataCast.eq.Cast_Data.of.Eq]
          ·
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              rw [DataOfVector.eq.FlattenMapData]
              have h_lt : (↑rₐ * (((s.eraseIdx 1).take d).drop (1 % (d ⊓ (s.eraseIdx 1).length))).prod + ↑qₐ) * ((s.eraseIdx 1).drop d).prod + ↑r < s.headD 1 * (s.tail.eraseIdx 0).prod := by
                rw [EraseIdxTail.eq.Drop_2]
                rw [← ProdEraseIdx.eq.Mul_ProdDrop_2]
                rw [Prod.eq.MulProdS (s.eraseIdx 1) d]
                apply AddMul.lt.Mul.of.Lt.Lt _ h_r
                rw [Prod.eq.MulProdS ((s.eraseIdx 1).take d) (1 % (d ⊓ (s.eraseIdx 1).length))]
                apply AddMul.lt.Mul.of.Lt.Lt h_rₐ h_qₐ
              let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
              simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₕrₕ]
              rw [Select_0.eq.Cast_Get.of.GtGet_0.GtLength_0]
              rw [DataCast.eq.Cast_Data.of.Eq (by simp)]
              simp [GetCast.eq.Get.of.Eq.fin]
              have h_tail_len : s.tail.length > 0 := by
                simp
                omega
              have h_k_tail : k < s.tail[0] := by
                simpa using h_k
              rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (h := h_tail_len) (i := ⟨k, h_k_tail⟩)]
              ·
                rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  unfold Tensor.toVector
                  rw [GetCast.eq.Get.of.Eq.fin]
                  ·
                    simp [GetCast.eq.Get.of.Eq.fin]
                    simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                    apply congrArg
                    simp
                    simp only [EraseIdxTail.eq.Drop_2] at h_rₕ_mod
                    simp [DropEraseIdx.eq.Drop.of.Le (show d ≥ 1 by omega)] at *
                    rw [ModAdd.eq.Mod.of.Dvd.left] at h_r'_mod
                    ·
                      have h_r_eq : r' = r.val := by grind
                      simp [h_r_eq]
                      have h_1_lt_min : 1 < ((d + 1) ⊓ s.length) := by omega
                      rw [EqMod.of.Lt h_1_lt_min]
                      rw [DropTake.eq.TakeDrop]
                      simp
                      rw [Drop_Add.eq.DropDrop, Drop_1.eq.Tail]
                      rw [MulAdd.eq.AddMulS]
                      rw [MulMul.eq.Mul_Mul]
                      have h_tail_drop : (s.drop d).tail = s.tail.drop d := by
                        rw [Tail.eq.Drop_1, Tail.eq.Drop_1, ← Drop_Add.eq.DropDrop, ← Drop_Add.eq.DropDrop]
                        rw [Nat.add_comm]
                      rw [h_tail_drop]
                      rw [← Prod.eq.MulProdS]
                      simp
                      rw [ProdEraseIdx.eq.MulProdS.of.Lt (d := d + 1) (by omega)] at h_q'_div
                      rw [Mul_Mul.eq.MulMul] at h_q'_div
                      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_q'_div
                      simp [← h_q_div] at h_q'_div
                      rw [← TakeEraseIdx.eq.EraseIdxTake.of.Le (by omega)] at h_q'_div
                      simp [h_q'_div] at h_qₑ_div h_rₑ_mod
                      simp [EqMod.of.Lt h_1_lt_min] at h_qₑ_div h_rₑ_mod
                      rw [TakeTake.eq.Take.of.Ge (show d + 1 ≥ 1 by simp)] at h_qₑ_div h_rₑ_mod
                      have := Mod.le.Max 1 (d ⊓ (s.eraseIdx 1).length)
                      rw [TakeTake.eq.Take.of.Ge (show d ≥ (1 % (d ⊓ (s.eraseIdx 1).length)) by omega)] at h_qₐ_div h_rₐ_mod
                      have h_length_ge := LengthEraseIdx.ge.SubLength_1 s 1
                      have h_prod := ProdDrop.eq.MulProdS (s := s) 2 (d - 1)
                      simp [show 2 + (d - 1) = d + 1 by omega] at h_prod
                      rw [ProdEraseIdx.eq.Mul_ProdDrop_2.of.GtLength_0 (by omega)] at h_t
                      if h_d : d = 1 then
                        subst h_d
                        simp
                        have h_q := q.isLt
                        simp [ProdRotate.eq.Prod] at h_q
                        have h_s_len : (s.eraseIdx 1).length ≥ 1 := by simp; omega
                        have h_mod_eq_0 : 1 % (1 ⊓ (s.eraseIdx 1).length) = 0 := by
                          simp [EqMin.of.Le h_s_len]
                        simp [h_mod_eq_0] at *
                        rw [EqMin.of.Le (by omega)] at h_rₑ
                        simp at h_rₑ
                        rw [TakeTake.eq.Take.of.Ge (show 2 ≥ 1 by omega)] at h_rₑ
                        rw [TailTail.eq.Drop_2] at h_qₕ_div
                        rw [ProdTakeEraseIdx_1.eq.Get_0.of.GtLength_0 (by omega)] at *
                        simp [h_rₐ] at ⊢ h_qₕ_div
                        rw [ProdTake_1.eq.Get_0.of.GtLength_0 (by omega)] at *
                        rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₕ_div h_qₑ_div
                        rw [Div.eq.Zero.of.Lt (by assumption)] at h_qₕ_div h_qₑ_div
                        simp at h_rₑ_mod
                        rw [EqMod.of.Lt h_q] at h_rₑ_mod
                        simp [h_qₕ_div, h_qₑ_div]
                        simp [h_rₑ_mod, h_qₐrₐ, h_rₐ, h_rₕ_mod, EqMod.of.Lt h_r]
                        simp [Add_Add.eq.AddAdd]
                      else if h : s.length = 2 then
                        have h_q := q.isLt
                        simp [ProdRotate.eq.Prod] at h_q
                        have h_length_eq_1 : (s.eraseIdx 1).length = s.length - 1 :=
                          LengthEraseIdx.eq.SubLength_1.of.GtLength (s := s) (i := 1) (by omega)
                        have h_mod_eq_0 : 1 % (d ⊓ (s.eraseIdx 1).length) = 0 := by
                          have h_d_pos : 0 < d := NeZero.pos d
                          rw [h_length_eq_1, h]
                          have hmin : d ⊓ 1 = 1 := by omega
                          rw [hmin]
                        simp [h_mod_eq_0] at *
                        rw [h, EqMin.of.Ge (by omega)] at h_rₑ
                        rw [TakeTake.eq.Take.of.Ge (show d + 1 ≥ 1 by omega)] at h_rₑ
                        rw [TailTail.eq.Drop_2] at *
                        simp [h_rₐ] at *
                        rw [ProdTake_1.eq.Get_0.of.GtLength_0 (show s.length > 0 by omega)] at *
                        simp [h_qₐ_div] at *
                        simp [← h_qr] at h_qₕ_div h_rₕ_mod
                        rw [ProdTakeEraseIdx.eq.MulProdTakeDrop_2.of.Gt_0.GtLength_0 (by omega) (by omega)] at h_qₑ_div
                        rw [Mul_Mul.eq.MulMul] at h_qₑ_div
                        rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₑ_div
                        rw [ModAdd.eq.Mod.of.Dvd.left] at h_rₑ_mod
                        ·
                          simp [h_qₑ_div]
                          rw [MulAdd.eq.AddMulS]
                          rw [MulMul.eq.Mul_Mul]
                          simp [← h_prod]
                          simp [Drop.eq.Nil.of.LeLength (show 2 ≥ s.length by omega)] at *
                          simp [Drop.eq.Nil.of.LeLength (show d + 1 ≥ s.length by omega)] at *
                          simp [h_q_div] at h_rₑ_mod
                          rw [EqMod.of.Lt h_t] at h_rₑ_mod
                          simp [h_rₑ_mod, h_qₕ_div, h_q_div, h_rₕ_mod]
                          simp [h_r, Div.eq.Zero.of.Lt h_t, Nat.mod_one]
                        ·
                          apply Dvd_Mul.of.Dvd
                          apply Get_0.dvd.ProdTakeEraseIdx.of.Gt_0.Gt_0.GtLength_1
                          repeat omega
                      else
                        have h_min_gt_1 : d ⊓ (s.eraseIdx 1).length > 1 := by
                          simp
                          constructor
                          repeat omega
                        have h_mod_eq_1 := EqMod.of.Lt h_min_gt_1
                        simp [h_mod_eq_1] at *
                        have h_min_gt_1 : (d + 1) ⊓ s.length > 1 := by
                          simp
                          constructor
                          repeat omega
                        have h_mod_eq_1 := EqMod.of.Lt h_min_gt_1
                        simp [h_mod_eq_1] at *
                        rw [TakeTake.eq.Take.of.Ge (show d + 1 ≥ 1 by omega)] at *
                        rw [TailTail.eq.Drop_2] at *
                        rw [ProdTake_1.eq.Get_0.of.GtLength_0 (show s.length > 0 by omega)] at *
                        rw [ProdTakeEraseIdx_1.eq.Get_0.of.GtLength_0 (by omega)] at *
                        rw [ProdTakeEraseIdx.eq.MulProdTakeDrop_2.of.Gt_0.GtLength_0 (by omega) (by omega)] at *
                        rw [Mul_Mul.eq.MulMul] at h_qₑ_div
                        rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₑ_div
                        rw [ModAdd.eq.Mod.of.Dvd.left] at h_rₑ_mod
                        ·
                          simp [h_qₑ_div]
                          rw [TailTakeEraseIdx.eq.TakeDrop.of.Gt_0 _ (by omega)] at *
                          rw [MulAdd.eq.AddMulS, MulMul.eq.Mul_Mul] at *
                          rw [← h_prod] at ⊢ h_qₕ_div
                          rw [AddAdd.eq.Add_Add] at h_qₕ_div
                          rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₕ_div
                          have h_rₑ_eq : (rₑ : ℕ) = (rₐ : ℕ) := h_rₑ_mod.trans h_rₐ_mod.symm
                          have h_x_lt : (qₐ : ℕ) * (s.drop (d + 1)).prod + ↑r < (s.drop 2).prod := by
                            rw [h_prod]
                            exact AddMul.lt.Mul.of.Lt.Lt h_qₐ h_r
                          have h_qₕ_eq : (qₕ : ℕ) = (rₐ : ℕ) := by
                            rw [Div.eq.Zero.of.Lt h_x_lt] at h_qₕ_div
                            simpa using h_qₕ_div
                          have h_rₕ_eq : (qₐ : ℕ) * (s.drop (d + 1)).prod + ↑r = (rₕ : ℕ) := by
                            have h := h_qₕrₕ
                            rw [← h_prod, h_qₕ_eq, AddAdd.eq.Add_Add] at h
                            exact Nat.add_left_cancel h
                          rw [h_rₑ_eq, ← h_qₐ_div, h_qₕ_eq, ← h_rₕ_eq]
                          ring
                        ·
                          apply Dvd_Mul.of.Dvd
                          apply Dvd_Mul
                    ·
                      apply Dvd_Mul.of.Dvd
                      apply ProdProd.dvd.ProdEraseIdx.of.Gt
                      omega
                  ·
                    apply ProdTake_1.eq.HeadD_1
                ·
                  simp [TailTail.eq.Drop_2]
            ·
              rw [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail]
              simp
              omega
          ·
            rw [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail]
            simp
            omega
          repeat {
            rw [MulProdS.eq.ProdAppend]
            rw [Rotate.eq.AppendDrop__Take]
          }
        ·
          rw [MulProdS.eq.ProdAppend]
          apply congrArg
          rw [← Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0 (by omega)]
          have := Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0 (s := s.eraseIdx 1) (by rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by omega)]; omega) (d - 1)
          rw [EqAddSub.of.Ge (by omega)] at this
          rw [← this]
          simp
          exact TailPermute.eq.PermuteEraseIdx.of.GtLength_1.pos h

@[path]
private lemma ndarray
  [NeZero d]
  {s : List ℕ}
  {k : ℕ}
-- given
  (h : s.length > 1)
  (h_k : k < s[1])
  (X : NDArray α s) :
-- imply
  (X.permuteHead (d + 1)).get ⟨k, by rwa [LengthPermuteHead.eq.Get_1.of.GtLength_1.Gt_1.ndarray (by linarith [NeZero.pos d]) h]⟩ ≃ (X.select ⟨1, by grind⟩ ⟨k, h_k⟩).permuteHead d := by
-- proof
  have h_d := NeZero.pos d
  have cast_apply : ∀ {β : Type u_1} {n n' : ℕ} (h : n = n') (v : Fin n → β) (i : Fin n'),
      cast (congrArg (fun n => Fin n → β) h) v i = v[(Fin.cast h.symm i)] := by
    intro β n n' h v i
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v i
  have cast_apply' : ∀ {β : Type u_1} {n n' : ℕ} (h : n = n') (v : Fin n → β),
      cast (congrArg (fun n => Fin n → β) h) v = v ∘ Fin.cast h.symm := by
    intro β n n' h v
    funext i
    exact cast_apply h v i
  have split_apply : ∀ {β : Type u_1} {s : List ℕ} {d : ℕ} (v : Fin s.prod → β)
    (i : Fin (s.take d).prod) (j : Fin (s.drop d).prod),
    have h_lt : i.val * (s.drop d).prod + j.val < s.prod := by
      rw [← s.prod_take_mul_prod_drop d]
      exact AddMul.lt.Mul i j
    Function.splitAt v d i j = v ⟨i.val * (s.drop d).prod + j.val, h_lt⟩ := by
    intro β s d v i j h_lt
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v i j
  have flatten_apply : ∀ {β : Type u_1} {m n : ℕ} (i : Fin m) (j : Fin n)
    (v : Fin m → Fin n → β),
    Function.flatten v (finProdFinEquiv (i, j)) = v i j := by
    intro β m n i j v
    simp [Function.flatten]
  have flatten_apply_add : ∀ {β : Type u_1} {m n t : ℕ} (i : Fin m) (j : Fin n)
    (h_t : t = i.val * n + j.val)
    (h_lt : t < m * n) (v : Fin m → Fin n → β),
    Function.flatten v ⟨t, h_lt⟩ = v i j := by
    intro β m n t i j h_t h_lt v
    have h_idx : (⟨t, h_lt⟩ : Fin (m * n)) = finProdFinEquiv (i, j) := by
      apply Fin.ext
      simp [h_t, Nat.mul_comm, Nat.add_comm]
    rw [h_idx]
    exact flatten_apply i j v
  have flatten_apply_cast : ∀ {β : Type u_1} {m n N : ℕ} (h : N = m * n)
    (z : Fin N) (i : Fin m) (j : Fin n)
    (hz : z.val = i.val * n + j.val) (v : Fin m → Fin n → β),
    Function.flatten v (Fin.cast h z) = v i j := by
    intro β m n N h z i j hz v
    have h_idx : Fin.cast h z = finProdFinEquiv (i, j) := by
      apply Fin.ext
      simp [hz, Nat.mul_comm, Nat.add_comm]
    rw [h_idx]
    exact flatten_apply i j v
  have flatten_apply_val : ∀ {β : Type u_1} {m n : ℕ} {z : Fin (m * n)}
    (i : Fin m) (j : Fin n)
    (hz : z.val = i.val * n + j.val) (v : Fin m → Fin n → β),
    Function.flatten v z = v i j := by
    intro β m n z i j hz v
    have h_idx : z = finProdFinEquiv (i, j) := by
      apply Fin.ext
      simp [hz, Nat.mul_comm, Nat.add_comm]
    rw [h_idx]
    exact flatten_apply i j v
  apply SEq.of.SEqDataS.Eq.ndarray
  ·
    simp
    rw [TailAppend.eq.AppendTail.of.GtLength_0]
    ·
      rw [DropEraseIdx.eq.Drop.of.Le (by omega)]
      simp
      apply TailRotateTake.eq.RotateTakeEraseIdx.of.GtLength_1 h
    ·
      simp
      omega
  ·
    let sh := (s.take (d + 1)).rotate 1 ++ s.drop (d + 1)
    have h0 : sh.length > 0 := by simp [sh]; omega
    have hlen := LengthPermuteHead.eq.Get_1.of.GtLength_1.Gt_1.ndarray (d := d + 1) (by omega) h X
    have hlen0 := Length.eq.Get_0.of.GtLength_0.ndarray h0 (X.permuteHead (d + 1))
    have hsh0 : sh[0] = s[1] := hlen0.symm.trans hlen
    have hk0 : k < sh[0] := by rwa [hsh0]
    let i₀ : Fin sh[0] := ⟨k, hk0⟩
    have htake := ProdTake_1.eq.Get_0.of.GtLength_0 h0 (s := sh)
    let i₁ := Fin.cast htake.symm i₀
    have h_split := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray
      (X := X.permuteHead (d + 1)) (i := i₀) h0
    simp only [GetElem.getElem] at h_split
    rw [SEq.cast.comm (V := fun n => Fin n → α) h_split]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [sh]
    ·
      rw [MulProdS.eq.ProdAppend]
    ·
      simp
      have h_prod : (((s.take (d + 1)).rotate 1 ++ s.drop (d + 1)).drop 1).prod =
          (((s.eraseIdx 1).take d).rotate 1).prod * ((s.eraseIdx 1).drop d).prod := by
        rw [← Tail.eq.Drop_1]
        rw [MulProdS.eq.ProdAppend]
        apply congrArg
        rw [← Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0 (by omega)]
        have := Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0 (s := s.eraseIdx 1) (by rw [LengthEraseIdx.eq.SubLength_1.of.GtLength (by omega)]; omega) (d - 1)
        rw [EqAddSub.of.Ge (by omega)] at this
        rw [← this]
        exact TailPermute.eq.PermuteEraseIdx.of.GtLength_1.pos h
      have h_shape_tail : ((s.take (d + 1)).rotate 1 ++ s.drop (d + 1)).tail =
          ((s.eraseIdx 1).take d).rotate 1 ++ (s.eraseIdx 1).drop d := by
        rw [TailAppend.eq.AppendTail.of.GtLength_0]
        ·
          rw [DropEraseIdx.eq.Drop.of.Le (by omega)]
          simp
          apply TailRotateTake.eq.RotateTakeEraseIdx.of.GtLength_1 h
        ·
          simp
          omega
      have h_shape_prod : (((s.take (d + 1)).rotate 1 ++ s.drop (d + 1)).drop 1).prod =
          (s.eraseIdx 1).prod := by
        rw [← Tail.eq.Drop_1, h_shape_tail, List.prod_append, ProdRotate.eq.Prod]
        exact List.prod_take_mul_prod_drop (s.eraseIdx 1) d
      apply SEq.of.All_EqGetS.Eq.fun h_prod
      intro t
      change Function.splitAt (X.permuteHead (d + 1)).data 1 i₁ t = _
      have h_t := t.isLt
      simp at h_t
      simp [TailAppend.eq.AppendTail.of.GtLength_0 (show ((s.take (d + 1)).rotate 1).length > 0 by simp; omega)] at h_t ⊢
      simp [TailRotateTake.eq.RotateTakeEraseIdx.of.GtLength_1 h] at h_t ⊢
      simp only [← DropEraseIdx.eq.Drop.of.Le (i := 1) (j := d) (by omega)] at h_t ⊢
      let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
      have h_q := q.isLt
      have h_r := r.isLt
      simp [ProdRotate.eq.Prod] at h_t
      let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
      have h_lt : k * (s.eraseIdx 1).prod + ↑t < ((s.take (d + 1)).rotate 1).prod * (s.drop (d + 1)).prod := by
        simp [ProdRotate.eq.Prod]
        rw [Prod.eq.Mul_ProdEraseIdx.of.GtLength h]
        exact AddMul.lt.Mul.of.Lt.Lt h_k h_t
      let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
      have h_q' := q'.isLt
      simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_q' h_q
      let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
      rw [split_apply (s := (s.take (d + 1)).rotate 1 ++ s.drop (d + 1)) (d := 1) (X.permuteHead (d + 1)).data i₁ t]
      unfold NDArray.permuteHead
      dsimp only
      rw [cast_apply]
      simp only [GetElem.fin]
      have hi₁ : i₁.val = k := by simp [i₁, i₀]
      simp only [hi₁]
      rw [flatten_apply_cast (i := q') (j := r')]
      ·
        rw [flatten_apply_val (i := q) (j := r) (hz := h_qr)]
        let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q
        let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
        have h_qₐ := qₐ.isLt
        have h_rₐ := rₐ.isLt
        let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
        let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
        have h_qₑ := qₑ.isLt
        have h_rₑ := rₑ.isLt
        have hrotL : (((s.take (d + 1)).drop (1 % (s.take (d + 1)).length)).prod * ((s.take (d + 1)).take (1 % (s.take (d + 1)).length)).prod) =
            ((s.take (d + 1)).rotate 1).prod := by
          rw [Rotate.eq.AppendDrop__Take, List.prod_append]
        have hrotR : ((((s.eraseIdx 1).take d).drop (1 % ((s.eraseIdx 1).take d).length)).prod * (((s.eraseIdx 1).take d).take (1 % ((s.eraseIdx 1).take d).length)).prod) =
            (((s.eraseIdx 1).take d).rotate 1).prod := by
          rw [Rotate.eq.AppendDrop__Take, List.prod_append]
        unfold NDArray.rotate
        dsimp only
        simp only [_root_.cast_cast]
        rw [cast_apply (h := hrotL)]
        simp only [GetElem.fin]
        conv_rhs => rw [cast_apply (h := hrotR)]
        simp only [GetElem.fin]
        rw [flatten_apply_cast (h := hrotL.symm) (z := q') (i := qₑ) (j := rₑ) (hz := h_qₑrₑ)]
        rw [flatten_apply_cast (h := hrotR.symm) (z := q) (i := qₐ) (j := rₐ) (hz := h_qₐrₐ)]
        unfold Function.transpose
        repeat rw [split_apply]
        unfold NDArray.select
        dsimp only
        have hsel : (⟨↑k, ↑(s.take (1 + 1)).prod, ↑s[1]⟩ : Slice).length (s.take (1 + 1)).prod * (s.drop (1 + 1)).prod = (s.eraseIdx 1).prod :=
          MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (d := 1) h h_k
        have hslice_len : (⟨↑k, ↑(s.take (1 + 1)).prod, ↑s[1]⟩ : Slice).length (s.take (1 + 1)).prod = s.headD 1 := by
          rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp (d := 1) h h_k]
          exact ProdTake_1.eq.HeadD_1 s
        rw [cast_apply (h := hsel)]
        simp only [GetElem.fin]
        have h_lt : (↑rₐ * (((s.eraseIdx 1).take d).drop (1 % ((s.eraseIdx 1).take d).length)).prod + ↑qₐ) * ((s.eraseIdx 1).drop d).prod + ↑r < s.headD 1 * (s.tail.eraseIdx 0).prod := by
          rw [EraseIdxTail.eq.Drop_2]
          rw [← ProdEraseIdx.eq.Mul_ProdDrop_2]
          rw [Prod.eq.MulProdS (s.eraseIdx 1) d]
          apply AddMul.lt.Mul.of.Lt.Lt _ h_r
          rw [Prod.eq.MulProdS ((s.eraseIdx 1).take d) (1 % ((s.eraseIdx 1).take d).length)]
          apply AddMul.lt.Mul.of.Lt.Lt h_rₐ h_qₐ
        let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
        let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
        have hprod_tail : (s.tail.eraseIdx 0).prod = (s.drop (1 + 1)).prod :=
          congrArg List.prod EraseIdxTail.eq.Drop_2
        have h_qₕrₕ' : (↑rₐ * (((s.eraseIdx 1).take d).drop (1 % ((s.eraseIdx 1).take d).length)).prod + ↑qₐ) * ((s.eraseIdx 1).drop d).prod + ↑r = ↑qₕ * (s.drop (1 + 1)).prod + ↑rₕ := by
          rwa [← hprod_tail]
        let iₕ := Fin.cast hslice_len.symm qₕ
        let rₕ' := Fin.cast hprod_tail rₕ
        have h_qₕrₕ'' : (↑rₐ * (((s.eraseIdx 1).take d).drop (1 % ((s.eraseIdx 1).take d).length)).prod + ↑qₐ) * ((s.eraseIdx 1).drop d).prod + ↑r = ↑iₕ * (s.drop (1 + 1)).prod + ↑rₕ' := by
          simpa [iₕ, rₕ'] using h_qₕrₕ'
        rw [flatten_apply_cast (h := hsel.symm) (i := iₕ) (j := rₕ') (hz := h_qₕrₕ'')]
        have hslice := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (d := 1) (j := k) (by grind) h_k
          (Function.splitAt X.data (1 + 1)) iₕ
        simp only [GetElem.fin] at hslice
        simp only [Fin.getElem_fin]
        rw [hslice]
        rw [split_apply]
        apply congrArg
        simp [iₕ, rₕ']
        have htail_prod : s.tail.prod = s[1] * (s.drop 2).prod := by
          rw [Prod.eq.Mul_ProdTail.of.GtLength_0 (s := s.tail) (by simp; omega)]
          have h1 : s.tail[0]'(by simp; omega) = s[1] := by simp
          rw [h1, TailTail.eq.Drop_2]
        have hrhs : (↑qₕ * s[1] + k) * (s.drop 2).prod + ↑rₕ = ↑qₕ * s.tail.prod + (k * (s.drop 2).prod + ↑rₕ) := by
          rw [htail_prod]
          ring
        rw [hrhs]
        clear cast_apply cast_apply' split_apply flatten_apply flatten_apply_add flatten_apply_cast flatten_apply_val
        clear hslice h_qₕrₕ'' h_qₕrₕ' hsel hslice_len hprod_tail h_shape_tail h_shape_prod rₕ' iₕ
        simp only [EraseIdxTail.eq.Drop_2] at h_rₕ_mod
        simp [DropEraseIdx.eq.Drop.of.Le (show d ≥ 1 by omega)] at *
        rw [ModAdd.eq.Mod.of.Dvd.left] at h_r'_mod
        ·
          have h_r_eq : r' = r.val := by grind
          simp [h_r_eq]
          have h_1_lt_min : 1 < ((d + 1) ⊓ s.length) := by omega
          rw [EqMod.of.Lt h_1_lt_min]
          rw [DropTake.eq.TakeDrop]
          simp
          rw [Drop_Add.eq.DropDrop, Drop_1.eq.Tail]
          rw [MulAdd.eq.AddMulS]
          rw [MulMul.eq.Mul_Mul]
          have h_tail_drop : (s.drop d).tail = s.tail.drop d := by
            rw [Tail.eq.Drop_1, Tail.eq.Drop_1, ← Drop_Add.eq.DropDrop, ← Drop_Add.eq.DropDrop]
            rw [Nat.add_comm]
          rw [h_tail_drop]
          rw [← Prod.eq.MulProdS]
          simp
          rw [ProdEraseIdx.eq.MulProdS.of.Lt (d := d + 1) (by omega)] at h_q'_div
          rw [Mul_Mul.eq.MulMul] at h_q'_div
          rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_q'_div
          simp [← h_q_div] at h_q'_div
          rw [← TakeEraseIdx.eq.EraseIdxTake.of.Le (by omega)] at h_q'_div
          simp [h_q'_div] at h_qₑ_div h_rₑ_mod
          simp [EqMod.of.Lt h_1_lt_min] at h_qₑ_div h_rₑ_mod
          rw [TakeTake.eq.Take.of.Ge (show d + 1 ≥ 1 by simp)] at h_qₑ_div h_rₑ_mod
          have := Mod.le.Max 1 (d ⊓ (s.eraseIdx 1).length)
          rw [TakeTake.eq.Take.of.Ge (show d ≥ (1 % (d ⊓ (s.eraseIdx 1).length)) by omega)] at h_qₐ_div h_rₐ_mod
          have h_length_ge := LengthEraseIdx.ge.SubLength_1 s 1
          have h_prod := ProdDrop.eq.MulProdS (s := s) 2 (d - 1)
          simp [show 2 + (d - 1) = d + 1 by omega] at h_prod
          rw [ProdEraseIdx.eq.Mul_ProdDrop_2.of.GtLength_0 (by omega)] at h_t
          if h_d : d = 1 then
            subst h_d
            simp
            have h_q := q.isLt
            simp [ProdRotate.eq.Prod] at h_q
            have h_s_len : (s.eraseIdx 1).length ≥ 1 := by simp; omega
            have h_mod_eq_0 : 1 % (1 ⊓ (s.eraseIdx 1).length) = 0 := by
              simp [EqMin.of.Le h_s_len]
            simp [h_mod_eq_0] at *
            rw [EqMin.of.Le (by omega)] at h_rₑ
            simp at h_rₑ
            rw [TakeTake.eq.Take.of.Ge (show 2 ≥ 1 by omega)] at h_rₑ
            rw [TailTail.eq.Drop_2] at h_qₕ_div
            rw [ProdTakeEraseIdx_1.eq.Get_0.of.GtLength_0 (by omega)] at *
            simp [h_rₐ] at ⊢ h_qₕ_div
            rw [ProdTake_1.eq.Get_0.of.GtLength_0 (by omega)] at *
            rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₕ_div h_qₑ_div
            rw [Div.eq.Zero.of.Lt (by assumption)] at h_qₕ_div h_qₑ_div
            simp at h_rₑ_mod
            rw [EqMod.of.Lt h_q] at h_rₑ_mod
            simp [h_qₕ_div, h_qₑ_div]
            simp [h_rₑ_mod, h_qₐrₐ, h_rₐ, h_rₕ_mod, EqMod.of.Lt h_r]
            simp [Add_Add.eq.AddAdd]
          else if h : s.length = 2 then
            have h_q := q.isLt
            simp [ProdRotate.eq.Prod] at h_q
            have h_length_eq_1 : (s.eraseIdx 1).length = s.length - 1 :=
              LengthEraseIdx.eq.SubLength_1.of.GtLength (s := s) (i := 1) (by omega)
            have h_mod_eq_0 : 1 % (d ⊓ (s.eraseIdx 1).length) = 0 := by
              have h_d_pos : 0 < d := NeZero.pos d
              rw [h_length_eq_1, h]
              have hmin : d ⊓ 1 = 1 := by omega
              rw [hmin]
            simp [h_mod_eq_0] at *
            rw [h, EqMin.of.Ge (by omega)] at h_rₑ
            rw [TakeTake.eq.Take.of.Ge (show d + 1 ≥ 1 by omega)] at h_rₑ
            rw [TailTail.eq.Drop_2] at *
            simp [h_rₐ] at *
            rw [ProdTake_1.eq.Get_0.of.GtLength_0 (show s.length > 0 by omega)] at *
            simp [h_qₐ_div] at *
            simp [← h_qr] at h_qₕ_div h_rₕ_mod
            rw [ProdTakeEraseIdx.eq.MulProdTakeDrop_2.of.Gt_0.GtLength_0 (by omega) (by omega)] at h_qₑ_div
            rw [Mul_Mul.eq.MulMul] at h_qₑ_div
            rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₑ_div
            rw [ModAdd.eq.Mod.of.Dvd.left] at h_rₑ_mod
            ·
              simp [h_qₑ_div]
              rw [MulAdd.eq.AddMulS]
              rw [MulMul.eq.Mul_Mul]
              simp [← h_prod]
              simp [Drop.eq.Nil.of.LeLength (show 2 ≥ s.length by omega)] at *
              simp [Drop.eq.Nil.of.LeLength (show d + 1 ≥ s.length by omega)] at *
              simp [h_q_div] at h_rₑ_mod
              rw [EqMod.of.Lt h_t] at h_rₑ_mod
              simp [h_rₑ_mod, h_qₕ_div, h_q_div, h_rₕ_mod]
              simp [h_r, Div.eq.Zero.of.Lt h_t, Nat.mod_one]
            ·
              apply Dvd_Mul.of.Dvd
              apply Get_0.dvd.ProdTakeEraseIdx.of.Gt_0.Gt_0.GtLength_1
              repeat omega
          else
            have h_min_gt_1 : d ⊓ (s.eraseIdx 1).length > 1 := by
              simp
              constructor
              repeat omega
            have h_mod_eq_1 := EqMod.of.Lt h_min_gt_1
            simp [h_mod_eq_1] at *
            have h_min_gt_1 : (d + 1) ⊓ s.length > 1 := by
              simp
              constructor
              repeat omega
            have h_mod_eq_1 := EqMod.of.Lt h_min_gt_1
            simp [h_mod_eq_1] at *
            rw [TakeTake.eq.Take.of.Ge (show d + 1 ≥ 1 by omega)] at *
            rw [TailTail.eq.Drop_2] at *
            rw [ProdTake_1.eq.Get_0.of.GtLength_0 (show s.length > 0 by omega)] at *
            rw [ProdTakeEraseIdx_1.eq.Get_0.of.GtLength_0 (by omega)] at *
            rw [ProdTakeEraseIdx.eq.MulProdTakeDrop_2.of.Gt_0.GtLength_0 (by omega) (by omega)] at *
            rw [Mul_Mul.eq.MulMul] at h_qₑ_div
            rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₑ_div
            rw [ModAdd.eq.Mod.of.Dvd.left] at h_rₑ_mod
            ·
              simp [h_qₑ_div]
              rw [TailTakeEraseIdx.eq.TakeDrop.of.Gt_0 _ (by omega)] at *
              rw [MulAdd.eq.AddMulS, MulMul.eq.Mul_Mul] at *
              rw [← h_prod] at ⊢ h_qₕ_div
              rw [AddAdd.eq.Add_Add] at h_qₕ_div
              rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₕ_div
              have h_rₑ_eq : (rₑ : ℕ) = (rₐ : ℕ) := h_rₑ_mod.trans h_rₐ_mod.symm
              have h_x_lt : (qₐ : ℕ) * (s.drop (d + 1)).prod + ↑r < (s.drop 2).prod := by
                rw [h_prod]
                exact AddMul.lt.Mul.of.Lt.Lt h_qₐ h_r
              have h_qₕ_eq : (qₕ : ℕ) = (rₐ : ℕ) := by
                rw [Div.eq.Zero.of.Lt h_x_lt] at h_qₕ_div
                simpa using h_qₕ_div
              have h_rₕ_eq : (qₐ : ℕ) * (s.drop (d + 1)).prod + ↑r = (rₕ : ℕ) := by
                have h := h_qₕrₕ
                rw [← h_prod, h_qₕ_eq, AddAdd.eq.Add_Add] at h
                exact Nat.add_left_cancel h
              rw [h_rₑ_eq, ← h_qₐ_div, h_qₕ_eq, ← h_rₕ_eq]
              ring
            ·
              apply Dvd_Mul.of.Dvd
              apply Dvd_Mul
        ·
          apply Dvd_Mul.of.Dvd
          apply ProdProd.dvd.ProdEraseIdx.of.Gt
          omega
      ·
        change k * (((s.take (d + 1)).rotate 1 ++ s.drop (d + 1)).drop 1).prod + ↑t =
          ↑q' * (s.drop (d + 1)).prod + ↑r'
        have hcoef : k * (((s.take (d + 1)).rotate 1 ++ s.drop (d + 1)).drop 1).prod =
            k * (s.eraseIdx 1).prod := by
          rw [h_shape_prod]
        rwa [hcoef]
      ·
        exact List.prod_append.symm


-- created on 2025-11-02
-- updated on 2026-12-20
