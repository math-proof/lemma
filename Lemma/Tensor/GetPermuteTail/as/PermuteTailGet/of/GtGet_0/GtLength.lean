import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.DropTail.eq.Drop
import Lemma.List.ProdDrop.dvd.ProdTail.of.Gt_0
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.TailAppend.eq.AppendTail.of.GtLength_0
import Lemma.Nat.DivAddMul.eq.Add_Div.of.Gt_0
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.ModAdd.eq.Mod.of.Dvd
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.LengthPermuteTail.eq.Get_0.of.GtLength
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool Fin List Nat Tensor Vector Set


@[path]
private lemma main
  {s : List ℕ}
  {k : ℕ}
-- given
  (h_d : s.length > d)
  (h_k : k < s[0])
  (X : Tensor α s) :
-- imply
  (X.permuteTail d).get ⟨k, by rwa [LengthPermuteTail.eq.Get_0.of.GtLength h_d]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0 (by omega)]⟩).permuteTail d := by
-- proof
  unfold permuteTail
  simp
  apply SEq.of.SEqDataS.Eq
  ·
    rw [TailAppend.eq.AppendTail.of.GtLength_0]
    ·
      rw [← TailTake.eq.TakeTail]
      simp [show (s.length - 1 - d + 1) = s.length - d by omega]
      simp [show (d ⊓ (s.length - 1) - 1) = (d ⊓ s.length - 1) by omega]
    ·
      simp
      omega
  ·
    simp
    rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨k, _⟩)]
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
          simp [TailAppend.eq.AppendTail.of.GtLength_0 (show (s.take (s.length - d)).length > 0 by simp; omega)] at h_t ⊢
          simp [ProdRotate.eq.Prod] at h_t ⊢
          simp [MulProdTailTake.eq.ProdTail.of.Gt_0 (show (s.length - d) > 0 by omega)] at h_t ⊢
          have h_lt : t < (s.tail.take (s.tail.length - d)).prod * ((s.tail.drop (s.tail.length - d)).rotate (d ⊓ s.tail.length - 1)).prod := by
            simp [ProdRotate.eq.Prod]
            simp only [Drop.eq.DropTail]
            rw [MulProdS.eq.ProdAppend]
            rwa [EqAppendTake__Drop]
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_lt
          have h_q := q.isLt
          have h_r := r.isLt
          let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
          have h_lt : k * s.tail.prod + ↑t < (s.take (s.length - d)).prod * ((s.drop (s.length - d)).rotate (d ⊓ s.length - 1)).prod := by
            simp [ProdRotate.eq.Prod]
            conv_rhs => rw [Prod.eq.Mul_ProdTail.of.GtLength_0 (by omega)]
            exact AddMul.lt.Mul.of.Lt.Lt h_k h_t
          let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
          have h_q' := q'.isLt
          have h_r' := r'.isLt
          simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r' h_r
          let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
          repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
          unfold Tensor.rotate
          simp
          repeat rw [GetCast.eq.Get.of.Eq.fin]
          let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
          let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
          have h_qₐ := qₐ.isLt
          have h_rₐ := rₐ.isLt
          simp at h_qₐ h_rₐ
          let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
          let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
          have h_qₑ := qₑ.isLt
          have h_rₑ := rₑ.isLt
          repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
          repeat rw [GetTranspose.eq.Get.fin]
          repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          simp
          rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨k, _⟩)]
          ·
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
              apply congrArg
              simp [ProdRotate.eq.Prod] at *
              rw [ModAdd.eq.Mod.of.Dvd.left] at h_r'_mod
              ·
                simp [show d ⊓ s.length = d by omega] at *
                simp [show (s.length - 1 - d + 1) = s.length - d by omega] at *
                simp [show d ⊓ (s.length - 1) = d by omega] at *
                simp [show s.length - (s.length - d) = d by omega] at *
                rw [ProdTail.eq.MulProdTailTake.of.Gt_0 (by omega) (d := s.length - d)] at h_q'_div
                rw [Mul_Mul.eq.MulMul] at h_q'_div
                rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_q'_div
                simp [h_q'_div, h_q_div]
                rw [MulAdd.eq.AddMulS]
                rw [MulMul.eq.Mul_Mul]
                rw [MulProdTailTake.eq.ProdTail.of.Gt_0 (by omega)]
                simp [AddAdd.eq.Add_Add]
                simp [h_qₐ_div, h_qₑ_div]
                simp [h_rₐ_mod, h_rₑ_mod]
                simp [h_r_mod, h_r'_mod]
              ·
                apply Dvd_Mul.of.Dvd
                apply ProdDrop.dvd.ProdTail.of.Gt_0
                omega
            ·
              simp
          ·
            omega
          ·
            intro _
            simpa
          ·
            rw [Rotate.eq.AppendDrop__Take]
            rw [ProdAppend.eq.MulProdS]
          ·
            rw [Rotate.eq.AppendDrop__Take]
            rw [ProdAppend.eq.MulProdS]
        ·
          simp [TailAppend.eq.AppendTail.of.GtLength_0 (show (s.take (s.length - d)).length > 0 by simp; omega)]
          simp [ProdRotate.eq.Prod]
          simp [MulProdTailTake.eq.ProdTail.of.Gt_0 (show (s.length - d) > 0 by omega)]
          simp only [Drop.eq.DropTail]
          rw [MulProdS.eq.ProdAppend]
          rw [EqAppendTake__Drop]
    ·
      simp
      omega
    ·
      rw [GetAppend.eq.Get.of.GtLength]
      ·
        intro _
        rwa [GetTake.eq.Get.of.GtLengthTake]
      ·
        simp
        omega

set_option maxHeartbeats 800000 in
@[path]
private lemma ndarray
  {s : List ℕ}
  {k : ℕ}
-- given
  (h_d : s.length > d)
  (h_k : k < s[0])
  (X : NDArray α s) :
-- imply
  (X.permuteTail d).get ⟨k, by rwa [LengthPermuteTail.eq.Get_0.of.GtLength.ndarray h_d]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray (by omega)]⟩).permuteTail d := by
-- proof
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
  apply SEq.of.SEqDataS.Eq.ndarray
  ·
    rw [TailAppend.eq.AppendTail.of.GtLength_0]
    ·
      rw [← TailTake.eq.TakeTail]
      simp [show (s.length - 1 - d + 1) = s.length - d by omega]
      simp [show (d ⊓ (s.length - 1) - 1) = (d ⊓ s.length - 1) by omega]
    ·
      simp
      omega
  ·
    let sh := s.take (s.length - d) ++ (s.drop (s.length - d)).rotate (d ⊓ s.length - 1)
    have h0 : sh.length > 0 := by simp [sh]; omega
    have hlen := LengthPermuteTail.eq.Get_0.of.GtLength.ndarray h_d X
    have hlen0 := Length.eq.Get_0.of.GtLength_0.ndarray h0 (X.permuteTail d)
    have hsh0 : sh[0] = s[0] := hlen0.symm.trans hlen
    have hk0 : k < sh[0] := by rwa [hsh0]
    let i₀ : Fin sh[0] := ⟨k, hk0⟩
    have htake := ProdTake_1.eq.Get_0.of.GtLength_0 h0 (s := sh)
    let i₁ := Fin.cast htake.symm i₀
    have h_split := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray
      (X := X.permuteTail d) (i := i₀) h0
    simp only [GetElem.getElem] at h_split
    rw [SEq.cast.comm (V := fun n => Fin n → α) h_split]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [sh]
    ·
      rw [MulProdS.eq.ProdAppend]
    ·
      have h_prod : ((s.take (s.length - d) ++ (s.drop (s.length - d)).rotate (d ⊓ s.length - 1)).drop 1).prod = (s.tail.take (s.tail.length - d)).prod * ((s.tail.drop (s.tail.length - d)).rotate (d ⊓ s.tail.length - 1)).prod := by
        simp [TailAppend.eq.AppendTail.of.GtLength_0 (show (s.take (s.length - d)).length > 0 by simp; omega)]
        simp [ProdRotate.eq.Prod]
        simp [MulProdTailTake.eq.ProdTail.of.Gt_0 (show (s.length - d) > 0 by omega)]
        simp only [Drop.eq.DropTail]
        rw [MulProdS.eq.ProdAppend]
        rw [EqAppendTake__Drop]
      apply SEq.of.All_EqGetS.Eq.fun h_prod
      intro t
      have h_t := t.isLt
      simp at h_t
      simp [TailAppend.eq.AppendTail.of.GtLength_0 (show (s.take (s.length - d)).length > 0 by simp; omega)] at h_t ⊢
      simp [ProdRotate.eq.Prod] at h_t ⊢
      simp [MulProdTailTake.eq.ProdTail.of.Gt_0 (show (s.length - d) > 0 by omega)] at h_t ⊢
      have h_lt : t < (s.tail.take (s.tail.length - d)).prod * ((s.tail.drop (s.tail.length - d)).rotate (d ⊓ s.tail.length - 1)).prod := by
        simp [ProdRotate.eq.Prod]
        simp only [Drop.eq.DropTail]
        rw [MulProdS.eq.ProdAppend]
        rwa [EqAppendTake__Drop]
      let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_lt
      have h_q := q.isLt
      have h_r := r.isLt
      let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
      have h_lt' : k * s.tail.prod + t < (s.take (s.length - d)).prod * ((s.drop (s.length - d)).rotate (d ⊓ s.length - 1)).prod := by
        simp [ProdRotate.eq.Prod]
        conv_rhs => rw [Prod.eq.Mul_ProdTail.of.GtLength_0 (by omega)]
        exact AddMul.lt.Mul.of.Lt.Lt h_k h_t
      have h_tail_prod : s.tail.prod = ((s.take (s.length - d) ++ (s.drop (s.length - d)).rotate (d ⊓ s.length - 1)).drop 1).prod := by
        rw [h_prod, ProdRotate.eq.Prod]
        exact (List.prod_take_mul_prod_drop s.tail (s.tail.length - d)).symm
      let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt'
      have h_q' := q'.isLt
      have h_r' := r'.isLt
      simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_r' h_r
      let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
      change Function.splitAt (X.permuteTail d).data 1 i₁ t = _
      rw [split_apply (s := s.take (s.length - d) ++ (s.drop (s.length - d)).rotate (d ⊓ s.length - 1)) (d := 1) (X.permuteTail d).data i₁ t]
      unfold NDArray.permuteTail Function.map
      dsimp only
      rw [cast_apply]
      simp only [GetElem.fin]
      have hi₁ : i₁.val = k := by simp [i₁, i₀]
      simp only [hi₁]
      rw [flatten_apply_cast (i := q') (j := r')]
      ·
        let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
        let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
        have h_qₐ := qₐ.isLt
        have h_rₐ := rₐ.isLt
        let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
        let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
        have h_qₑ := qₑ.isLt
        have h_rₑ := rₑ.isLt
        have hrot' : ((s.drop (s.length - d)).drop ((d ⊓ s.length - 1) % (s.drop (s.length - d)).length)).prod * ((s.drop (s.length - d)).take ((d ⊓ s.length - 1) % (s.drop (s.length - d)).length)).prod = ((s.drop (s.length - d)).rotate (d ⊓ s.length - 1)).prod := by
          rw [Rotate.eq.AppendDrop__Take, List.prod_append]
        have hrot : ((s.tail.drop (s.tail.length - d)).drop ((d ⊓ s.tail.length - 1) % (s.tail.drop (s.tail.length - d)).length)).prod * ((s.tail.drop (s.tail.length - d)).take ((d ⊓ s.tail.length - 1) % (s.tail.drop (s.tail.length - d)).length)).prod = ((s.tail.drop (s.tail.length - d)).rotate (d ⊓ s.tail.length - 1)).prod := by
          rw [Rotate.eq.AppendDrop__Take, List.prod_append]
        unfold NDArray.rotate Function.transpose
        dsimp only
        simp only [_root_.cast_cast]
        rw [cast_apply (h := hrot')]
        simp only [GetElem.fin]
        conv_rhs =>
          enter [1, i]
          rw [cast_apply' (h := hrot)]
        rw [flatten_apply_cast (i := qₑ) (j := rₑ),
          flatten_apply_add q r h_qr h_lt]
        ·
          simp only [Function.comp_apply]
          rw [flatten_apply_cast (h := hrot.symm) (i := qₐ) (j := rₐ)]
          ·
            rw [split_apply, split_apply, split_apply, split_apply]
            have hget := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray
              (X := X) (i := ⟨k, h_k⟩) (by omega)
            simp only [GetElem.getElem] at hget
            rw [SEq.cast.comm (V := fun n => Fin n → α) hget]
            rw [cast_apply]
            simp only [GetElem.fin]
            rw [split_apply (s := s) (d := 1) X.data]
            apply congrArg X.data
            apply Fin.ext
            simp only [Fin.val_cast]
            let h_val : q'.val * (s.drop (s.length - d)).prod + (rₑ.val * ((s.drop (s.length - d)).drop ((d ⊓ s.length - 1) % (s.drop (s.length - d)).length)).prod + qₑ.val) = k * (s.drop 1).prod + (q.val * (s.tail.drop (s.tail.length - d)).prod + (rₐ.val * ((s.tail.drop (s.tail.length - d)).drop ((d ⊓ s.tail.length - 1) % (s.tail.drop (s.tail.length - d)).length)).prod + qₐ.val)) := by
              have hdrop1 : (s.drop 1).prod = s.tail.prod := congrArg List.prod (Tail.eq.Drop_1 s).symm
              rw [hdrop1]
              simp only [ProdRotate.eq.Prod] at h_q'_div h_r'_mod h_q_div h_r_mod
              rw [ModAdd.eq.Mod.of.Dvd.left] at h_r'_mod
              ·
                simp only [show d ⊓ s.length = d by omega] at h_q'_div h_r'_mod h_q_div h_r_mod ⊢
                rw [ProdTail.eq.MulProdTailTake.of.Gt_0 (by omega) (d := s.length - d)] at h_q'_div
                rw [Mul_Mul.eq.MulMul] at h_q'_div
                have hdrop_prod_pos : 0 < (s.drop (s.length - d)).prod := by
                  rw [Prod.eq.ProdRotate (s.drop (s.length - d)) (d ⊓ s.length - 1)]
                  exact Nat.pos_of_ne_zero (Fin.pos r').ne'
                rw [DivAddMul.eq.Add_Div.of.Gt_0 hdrop_prod_pos] at h_q'_div
                simp only [h_q'_div, h_q_div]
                rw [MulAdd.eq.AddMulS]
                rw [MulMul.eq.Mul_Mul]
                rw [MulProdTailTake.eq.ProdTail.of.Gt_0 (by omega)]
                simp only [AddAdd.eq.Add_Add]
                have hdrop : s.tail.drop (s.tail.length - d) = s.drop (s.length - d) := by
                  simp only [Tail.eq.Drop_1, List.length_drop]
                  rw [List.drop_drop]
                  congr 1
                  omega
                simp only [hdrop] at h_q_div h_r_mod h_qₐ_div h_rₐ_mod
                simp [h_qₐ_div, h_qₑ_div, h_rₐ_mod, h_rₑ_mod, h_r_mod, h_r'_mod]
                have hmin : d ⊓ (s.length - 1) = d := by omega
                have hlen : s.length - 1 - d + 1 = s.length - d := by omega
                have hsub : s.length - (s.length - d) = d := by omega
                simp only [hmin, hlen, hsub, show d ⊓ s.length = d by omega]
              ·
                apply Dvd_Mul.of.Dvd
                apply ProdDrop.dvd.ProdTail.of.Gt_0
                omega
            exact h_val
            all_goals exact congrArg List.prod (Tail.eq.Drop_1 s).symm
          ·
            exact h_qₐrₐ
        ·
          exact h_qₑrₑ
      ·
        change k * _ + t.val = _
        exact (congrArg (fun n => k * n + t.val) h_tail_prod).symm.trans h_q'r'
      ·
        exact List.prod_append.symm


-- created on 2025-12-02
-- updated on 2026-12-27
