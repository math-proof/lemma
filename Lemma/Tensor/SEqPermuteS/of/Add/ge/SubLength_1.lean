import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.List.Permute.of.Add.ge.SubLength_1
import Lemma.List.ProdPermute.eq.Prod
import Lemma.Nat.Add_1.ge.Mod1
import Lemma.Nat.Eq.of.Sub.eq.Zero.Ge
import Lemma.Nat.EqMod_1'0
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEqPermuteHeadS.of.LeLength
import Lemma.Tensor.SEqPermuteTail_1
open Nat Tensor Bool List Vector Fin
set_option maxHeartbeats 200000


@[path]
private lemma main
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i + d ≥ s.length - 1)
  (X : Tensor α s) :
-- imply
  X.permute i d ≃ X.permute i (s.length - 1 - i : ℕ) := by
-- proof
  if h_d : i + d = s.length - 1 then
    have h_d : d = s.length - 1 - i := by omega
    subst h_d
    rfl
  else
    have h_d := Gt.of.Ge.Ne h h_d
    rw [@Tensor.Permute.eq.Ite]
    simp
    split_ifs with h_d0 h_pos? h_i h_length
    ·
      omega
    ·
      have h_s : 0 < s.length := by omega
      have h_i : i = ⟨0, h_s⟩ := by aesop
      subst h_i
      simp_all
      apply SEqCast.of.SEq.Eq
      ·
        simp [Permute.eq.AppendRotateTake___Drop.of.EqVal_0]
      ·
        rw [@Tensor.Permute.eq.Ite]
        simp
        split_ifs with h_s h_s_length h_0
        ·
          have h_s : s.length = 1 := by omega
          apply SEq_Cast.of.SEq.Eq
          ·
            simp [h_s]
            rw [EqPermute]
          ·
            have := SEqPermuteHeadS.of.LeLength (s := s) (n := d + 1) (by omega) X
            rw [h_s] at this
            apply this.trans
            apply SEqPermuteHead_1
        ·
          apply SEq_Cast.of.SEq.Eq
          ·
            simp [Permute.eq.AppendRotateTake___Drop.of.EqVal_0]
          ·
            rw [EqAddSub.of.Ge (by omega)]
            apply SEqPermuteHeadS.of.LeLength (s := s) (n := d + 1) (by omega) X
        ·
          have h_s := Eq.of.Sub.eq.Zero.Ge (by omega) h_0.symm
          apply SEq_Cast.of.SEq.Eq
          ·
            simp [h_s]
            rw [EqPermute]
          ·
            have := SEqPermuteHeadS.of.LeLength (s := s) (n := d + 1) (by omega) X
            rw [h_s] at this
            apply this.trans
            have := SEqPermuteHead_1 X
            apply this.trans
            rw [show (1 - (s.length - 1 : ℕ) : ℤ).toNat = 1 by omega]
            have := SEqPermuteTail_1 X
            symm
            apply this.trans
            rfl
        ·
          grind
    ·
      apply SEq.of.SEqDataS.Eq
      ·
        rw [Permute.of.Add.ge.SubLength_1 (by omega)]
      ·
        simp
        apply SEqCast.of.SEq.Eq
        ·
          rw [MulProdS.eq.ProdAppend]
          apply congrArg
          rw [Permute.eq.Append_AppendRotateTakeDrop]
        ·
          rw [@Tensor.Permute.eq.Ite]
          simp
          split_ifs with h_s h_s_length h_i0
          ·
            rw [DataCast.eq.Cast_Data.of.Eq]
            ·
              apply SEq_Cast.of.SEq.Eq
              ·
                simp [h_s]
                rw [EqPermute]
              ·
                apply SEq.of.All_EqGetS.Eq
                ·
                  intro t
                  have h_t := t.isLt
                  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
                  let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
                  have h_r := r.isLt
                  simp only [ProdAppend.eq.MulProdS] at h_r
                  simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
                  unfold Tensor.permuteHead
                  simp [GetElem.getElem]
                  rw [GetCast.eq.Get.of.Eq.fin]
                  ·
                    let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
                    let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                    have h_qₐ := qₐ.isLt
                    have h_rₐ := rₐ.isLt
                    simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₐ
                    simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
                    unfold Tensor.rotate
                    simp
                    rw [GetCast.eq.Get.of.Eq.fin]
                    ·
                      let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_qₐ
                      let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                      rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₕrₕ]
                      rw [GetTranspose.eq.Get.fin]
                      repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                      apply congrArg
                      simp [h_qr]
                      simp [Drop.eq.Nil.of.LeLength (show i + (d + 1) ≥ s.length by omega)] at h_rₐ h_qₐ_div ⊢
                      simp [h_rₐ]
                      simp [ProdRotate.eq.Prod]
                      simp [EqTake.of.LeLength (show (d + 1) ≥ (s.drop i).length by simp; omega)]
                      simp [h_qₕ_div, h_rₕ_mod]
                      rw [EqMin.of.Ge (by omega)]
                      rw [TakeTake.eq.Take.of.Ge (Add_1.ge.Mod1 d (s.length - i))]
                      simp [h_qₐ_div]
                      rw [ProdRotate.eq.Prod] at h_r
                      rw [MulProdS.eq.ProdAppend] at h_r
                      simp at h_r
                      rw [SubSub.comm] at h_s
                      have h_i := Eq.of.Sub.eq.Zero.Ge (by omega) h_s
                      simp [h_i]
                      left
                      apply EqMod_1'0
                    ·
                      rw [MulProdS.eq.ProdAppend]
                      rw [Rotate.eq.AppendDrop__Take]
                  ·
                    rw [MulProdS.eq.ProdAppend]
                ·
                  rw [MulProdS.eq.ProdAppend]
                  rw [← Permute.eq.Append_AppendRotateTakeDrop]
                  rw [ProdPermute.eq.Prod]
            ·
              simp [h_s]
              rw [EqPermute]
          ·
            simp
            apply SEq_Cast.of.SEq.Eq
            ·
              rw [MulProdS.eq.ProdAppend]
              rw [Permute.eq.Append_AppendRotateTakeDrop]
            ·
              rw [show (s.length - 1 - i + 1) = s.length - i by omega]
              apply SEq.of.All_EqGetS.Eq
              ·
                intro t
                have h_t := t.isLt
                let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
                let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
                have h_r := r.isLt
                simp only [ProdAppend.eq.MulProdS] at h_r
                simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
                unfold Tensor.permuteHead
                simp
                have h_take : (s.drop i).take (d + 1) = (s.drop i).take (s.length - i) := by
                  repeat rw [EqTake.of.LeLength]
                  repeat simp
                  omega
                have h_drop : (s.drop i).drop (d + 1) = (s.drop i).drop (s.length - i) := by
                  simp
                  repeat omega
                simp only [h_take, h_drop] at h_t
                let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_t
                let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
                simp [GetFlatten.eq.Get.of.Eq_AddMul h_q'r']
                have h_r' := r'.isLt
                simp only [ProdAppend.eq.MulProdS] at h_r'
                simp [GetElem.getElem]
                repeat rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
                  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
                  have h_qₐ := qₐ.isLt
                  have h_rₐ := rₐ.isLt
                  simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₐ
                  simp [Drop.eq.Nil.of.LeLength (show i + (d + 1) ≥ s.length by omega)] at h_q_div h_r_mod h_rₐ h_qₐ_div
                  simp [EqTake.of.LeLength (show d + 1 ≥ (s.drop i).length by simp; omega)] at h_q_div h_r_mod
                  simp [EqTake.of.LeLength (show (s.length - i) ≥ (s.drop i).length by simp)] at h_q'_div h_r'_mod
                  simp [ProdRotate.eq.Prod] at h_q_div h_r_mod h_q'_div h_r'_mod
                  have h_q_eq : q = q' := by grind
                  have h_r_eq : r.val = r'.val := by grind
                  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
                  let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                  have h_qₑ := qₑ.isLt
                  have h_rₑ := rₑ.isLt
                  simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₑ
                  simp at h_rₑ h_qₑ_div
                  have h_qₐₑ_eq : qₐ.val = qₑ.val := by grind
                  repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
                  unfold Tensor.rotate
                  repeat rw [GetCast.eq.Get.of.Eq.fin]
                  ·
                    let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_qₐ
                    let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                    let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.Lt_Mul h_qₑ
                    let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
                    have h_qₕᵢ_eq : qₕ.val = qᵢ.val := by grind
                    have h_rₕᵢ_eq : rₕ.val = rᵢ.val := by grind
                    repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
                    repeat rw [GetTranspose.eq.Get.fin]
                    repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                    apply congrArg
                    simp [h_q_eq, h_rₐ, h_rₑ]
                    rw [EqMin.of.Ge (by omega)]
                    simp [TakeDrop.eq.DropTake]
                    simp [EqTake.of.LeLength (show (i + (d + 1)) ≥ s.length by omega)]
                    simp [Drop.eq.Nil.of.LeLength (show i + (d + 1) ≥ s.length by omega)]
                    simp [h_qₕᵢ_eq, h_rₕᵢ_eq]
                  ·
                    rw [MulProdS.eq.ProdAppend]
                  .
                    rw [Rotate.eq.AppendDrop__Take]
                  ·
                    rw [MulProdS.eq.ProdAppend]
                  .
                    rw [Rotate.eq.AppendDrop__Take]
                repeat rw [MulProdS.eq.ProdAppend]
              ·
                repeat rw [MulProdS.eq.ProdAppend]
                repeat rw [← Permute.eq.Append_AppendRotateTakeDrop]
                have := Permute.eq.Append_AppendRotateTakeDrop (s := s) (i := i) (d := s.length - 1 - i)
                simp [show (s.length - 1 - i + 1) = s.length - i by omega] at this
                simp [← this]
                repeat rw [ProdPermute.eq.Prod]
          repeat grind
    repeat omega

private lemma heq_fun_apply
  {m n : ℕ} {f : Fin m → β} {g : Fin n → β}
-- given
  (h : f ≍ g)
  (h' : m = n)
  (i : Fin m) :
-- imply
  f[i] = g[i.cast h'] := by
-- proof
  subst h'
  exact congrFun (eq_of_heq h) i

private lemma flatten_heq
  {m n n' : ℕ} {f : Fin m → Fin n → β} {g : Fin m → Fin n' → β}
-- given
  (h : ∀ j : Fin m, f[j] ≍ g[j])
  (h' : n = n') :
-- imply
  f.flatten ≍ g.flatten := by
-- proof
  subst h'
  have hf : f = g := funext fun j => eq_of_heq (h j)
  subst hf
  rfl

private lemma permute_succ_pos
  {s : List ℕ} {i : Fin s.length} {k : ℕ}
-- given
  (h : (s.drop i).length ≤ k + 2)
  (X : NDArray α s) :
-- imply
  X.permute i ((k + 1 : ℕ) : ℤ) ≃ X.permute i ((k + 2 : ℕ) : ℤ) := by
-- proof
  simp only [NDArray.permute]
  split_ifs with hi0
  ·
    have hs : s.length ≤ k + 2 := by simpa [hi0] using h
    have hs3 : s.length ≤ k + 3 := by omega
    have hAB : X.permuteHead (k + 2) ≃ X.permuteHead (k + 3) :=
      (PermuteHead.as.Rotate.of.LeLength.ndarray hs X).trans
        (PermuteHead.as.Rotate.of.LeLength.ndarray hs3 X).symm
    have e1 : ((s.take (k + 2)).rotate 1 ++ s.drop (k + 2)) = s.permute i ((k + 1 : ℕ) : ℤ) :=
      (Permute.eq.AppendRotateTake___Drop.of.EqVal_0 (s := s) (i := i) hi0 (k + 1)).symm
    have e2 : ((s.take (k + 3)).rotate 1 ++ s.drop (k + 3)) = s.permute i ((k + 2 : ℕ) : ℤ) :=
      (Permute.eq.AppendRotateTake___Drop.of.EqVal_0 (s := s) (i := i) hi0 (k + 2)).symm
    refine CastCongrArg.as.CastCongrArg.SEq.Eq.Eq e1 e2 hAB
  ·
    have h'1 : (i : ℕ) + (k + 1) ≥ s.length - 1 := by
      simp only [List.length_drop] at h
      omega
    have h'2 : (i : ℕ) + (k + 2) ≥ s.length - 1 := by omega
    have hshape : s.permute i ((k + 1 : ℕ) : ℤ) = s.permute i ((k + 2 : ℕ) : ℤ) :=
      (Permute.of.Add.ge.SubLength_1 (s := s) (i := i) (d := k + 1) h'1).trans
        (Permute.of.Add.ge.SubLength_1 (s := s) (i := i) (d := k + 2) h'2).symm
    apply SEq.of.SEqDataS.Eq.ndarray hshape
    have hprod : (s.permute i ((k + 1 : ℕ) : ℤ)).prod = (s.permute i ((k + 2 : ℕ) : ℤ)).prod :=
      congrArg List.prod hshape
    apply Vector.SEq.of.All_EqGetS.Eq.fun hprod
    intro t
    have hprodL : (s.permute i ((k + 1 : ℕ) : ℤ)).prod =
        (s.take i).prod * (((s.drop i).take (k + 2)).rotate 1 ++ (s.drop i).drop (k + 2)).prod :=
      ProdPermute.eq.MulProd_ProdAppend i (k + 1)
    have hprodR : (s.permute i ((k + 2 : ℕ) : ℤ)).prod =
        (s.take i).prod * (((s.drop i).take (k + 1 + 2)).rotate 1 ++ (s.drop i).drop (k + 1 + 2)).prod :=
      ProdPermute.eq.MulProd_ProdAppend i (k + 2)
    change (cast (congrArg (fun n => Fin n → α) hprodL.symm)
        (Function.flatten fun j =>
          (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (k + 2)).data))[t] =
      (cast (congrArg (fun n => Fin n → α) hprodR.symm)
        (Function.flatten fun j =>
          (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (k + 1 + 2)).data))[Fin.cast hprod t]
    simp only [GetElem.fin]
    rw [GetCast.eq.Get.of.Eq.fun (h := hprodL.symm)]
    rw [GetCast.eq.Get.of.Eq.fun (h := hprodR.symm)]
    have hUL : (((s.drop ↑i).take (k + 2)).rotate 1 ++ (s.drop ↑i).drop (k + 2)).prod = (s.drop ↑i).prod := by
      rw [EqTake.of.LeLength h, Drop.eq.Nil.of.LeLength h]
      simp [ProdRotate.eq.Prod]
    have hUR : (((s.drop ↑i).take (k + 1 + 2)).rotate 1 ++ (s.drop ↑i).drop (k + 1 + 2)).prod = (s.drop ↑i).prod := by
      have h2 : (s.drop ↑i).length ≤ k + 1 + 2 := by omega
      rw [EqTake.of.LeLength h2, Drop.eq.Nil.of.LeLength h2]
      simp [ProdRotate.eq.Prod]
    have hU : (((s.drop ↑i).take (k + 2)).rotate 1 ++ (s.drop ↑i).drop (k + 2)).prod =
        (((s.drop ↑i).take (k + 1 + 2)).rotate 1 ++ (s.drop ↑i).drop (k + 1 + 2)).prod :=
      hUL.trans hUR.symm
    have flatten_at : ∀ {β : Type _} {m n : ℕ} (v : Fin m → Fin n → β) (idx : Fin (m * n))
      (qq : Fin m) (rr : Fin n) (hh : idx.val = qq.val * n + rr.val),
      Function.flatten v idx = v qq rr := by
      intro β m n v idx qq rr hh
      have h_k : idx = finProdFinEquiv (qq, rr) := by
        apply Fin.ext
        simp [hh, Nat.mul_comm, Nat.add_comm]
      simp [h_k, Function.flatten, Equiv.symm_apply_apply]
    let UL : List ℕ := ((s.drop ↑i).take (k + 2)).rotate 1 ++ (s.drop ↑i).drop (k + 2)
    let UR : List ℕ := ((s.drop ↑i).take (k + 1 + 2)).rotate 1 ++ (s.drop ↑i).drop (k + 1 + 2)
    let idxL : Fin ((s.take ↑i).prod * UL.prod) := Fin.cast hprodL t
    let idxR : Fin ((s.take ↑i).prod * UR.prod) := Fin.cast hprodR (Fin.cast hprod t)
    change Function.flatten (fun j => (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (k + 2)).data) idxL =
      Function.flatten (fun j => (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (k + 1 + 2)).data) idxR
    let ⟨qL, rL, h_qrL⟩ := Any_Eq_AddMul.Lt_Mul idxL.isLt
    let ⟨qR, rR, h_qrR⟩ := Any_Eq_AddMul.Lt_Mul idxR.isLt
    rw [flatten_at (v := fun j => (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (k + 2)).data) (idx := idxL) (qq := qL) (rr := rL) h_qrL]
    rw [flatten_at (v := fun j => (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (k + 1 + 2)).data) (idx := idxR) (qq := qR) (rr := rR) h_qrR]
    have hidx : (idxL : ℕ) = (idxR : ℕ) := rfl
    let rR' : Fin UL.prod := Fin.cast hU.symm rR
    have hqprod : (qR : ℕ) * UR.prod = (qR : ℕ) * UL.prod :=
      congrArg (fun n => (qR : ℕ) * n) hU.symm
    have hrval : (rR' : ℕ) = (rR : ℕ) := rfl
    have h_qrR' : (idxR : ℕ) = (qR : ℕ) * UL.prod + (rR' : ℕ) := calc
      _ = (qR : ℕ) * UR.prod + (rR : ℕ) := h_qrR
      _ = (qR : ℕ) * UL.prod + (rR : ℕ) := by rw [hqprod]
      _ = (qR : ℕ) * UL.prod + (rR' : ℕ) := by rw [hrval]
    have h_eq' : (qL : ℕ) * UL.prod + (rL : ℕ) = (qR : ℕ) * UL.prod + (rR' : ℕ) :=
      h_qrL.symm.trans (hidx.trans h_qrR')
    have hqr := Eq.Eq.of.AddMul.Lt.Lt (n := UL.prod) (i := (qL : ℕ)) (j := (rL : ℕ))
      (i' := (qR : ℕ)) (j' := (rR' : ℕ)) rL.isLt rR'.isLt h_eq'.symm
    have hq : qL = qR := Fin.ext (by omega)
    have hr : rR = Fin.cast hU rL := by
      apply Fin.ext
      change (rR : ℕ) = (rL : ℕ)
      exact hqr.2
    rw [← hq, hr]
    let row : NDArray α (s.drop ↑i) := ⟨Function.splitAt X.data (↑i) qL⟩
    have hshapeL : UL = (s.drop ↑i).rotate 1 := by
      simp only [UL, EqTake.of.LeLength h, Drop.eq.Nil.of.LeLength h, List.append_nil]
    have hshapeR : UR = (s.drop ↑i).rotate 1 := by
      have h2 : (s.drop ↑i).length ≤ k + 1 + 2 := by omega
      simp only [UR, EqTake.of.LeLength h2, Drop.eq.Nil.of.LeLength h2, List.append_nil]
    have h1 : row.permuteHead (k + 2) ≃ row.rotate 1 :=
      PermuteHead.as.Rotate.of.LeLength.ndarray h row
    have h2 : row.permuteHead (k + 1 + 2) ≃ row.rotate 1 :=
      PermuteHead.as.Rotate.of.LeLength.ndarray (by omega) row
    have hdata1 : Function.SEq (row.permuteHead (k + 2)).data (row.rotate 1).data :=
      (SEq.is.SEqDataS.of.Eq.ndarray (A := row.permuteHead (k + 2))
        (B := row.rotate 1) hshapeL).mp h1
    have hdata2 : Function.SEq (row.permuteHead (k + 1 + 2)).data (row.rotate 1).data :=
      (SEq.is.SEqDataS.of.Eq.ndarray (A := row.permuteHead (k + 1 + 2))
        (B := row.rotate 1) hshapeR).mp h2
    have h12 : (row.permuteHead (k + 2)).data ≍ (row.permuteHead (k + 1 + 2)).data :=
      hdata1.2.trans hdata2.2.symm
    refine heq_fun_apply h12 hU rL

private lemma permute_succ_zero
  {s : List ℕ} {i : Fin s.length}
-- given
  (h : (s.drop i).length ≤ 1)
  (X : NDArray α s) :
-- imply
  X.permute i (0 : ℤ) ≃ X.permute i (1 : ℤ) := by
-- proof
  simp only [NDArray.permute]
  split_ifs with hi0
  ·
    have hs : s.length ≤ 1 := by simpa [hi0] using h
    have hs1 : s.length = 1 := by
      have := i.isLt
      omega
    have hs2 : s.length ≤ 2 := by omega
    have h1 : X.permuteHead s.length ≃ X := by
      rw [hs1]
      exact Tensor.SEqPermuteHead_1.ndarray X
    have hAB : X.permuteHead 2 ≃ X :=
      (Tensor.SEqPermuteHeadS.of.LeLength.ndarray hs2 X).trans h1
    have e0 : s = s.permute i (0 : ℤ) := by simp [EqPermute]
    have e1 : ((s.take (1 + 1)).rotate 1 ++ s.drop (1 + 1)) = s.permute i (1 : ℤ) :=
      (Permute.eq.AppendRotateTake___Drop.of.EqVal_0 (s := s) (i := i) hi0 1).symm
    refine CastCongrArg.as.CastCongrArg.SEq.Eq.Eq e0 e1 hAB.symm
  ·
    have h'0 : (i : ℕ) + 0 ≥ s.length - 1 := by
      simp only [List.length_drop] at h
      omega
    have h'1 : (i : ℕ) + 1 ≥ s.length - 1 := by omega
    have hshape : s.permute i ((0 : ℕ) : ℤ) = s.permute i ((1 : ℕ) : ℤ) :=
      (Permute.of.Add.ge.SubLength_1 (s := s) (i := i) (d := 0) h'0).trans
        (Permute.of.Add.ge.SubLength_1 (s := s) (i := i) (d := 1) h'1).symm
    apply SEq.of.SEqDataS.Eq.ndarray hshape
    have hdataL : Function.SEq (X.permute i (0 : ℤ)).data X.data := by
      simp only [NDArray.permute]
      exact Tensor.DataCast.as.Data.of.Eq.ndarray (by simp [EqPermute]) X
    have hperm1 : s.permute i ((1 : ℕ) : ℤ) = s :=
      hshape.symm.trans (EqPermute i)
    have hprod_s : (s.permute i ((1 : ℕ) : ℤ)).prod = s.prod :=
      congrArg List.prod hperm1
    have hprodR : (s.permute i ((1 : ℕ) : ℤ)).prod =
        (s.take ↑i).prod * (((s.drop ↑i).take (0 + 2)).rotate 1 ++ (s.drop ↑i).drop (0 + 2)).prod :=
      ProdPermute.eq.MulProd_ProdAppend i 1
    have hdataR : Function.SEq
      (cast (congrArg (fun n => Fin n → α) hprodR.symm)
        (Function.flatten fun j =>
          (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (0 + 2)).data))
      X.data := by
      apply Vector.SEq.of.All_EqGetS.Eq.fun hprod_s
      intro t
      simp only [GetElem.fin]
      rw [GetCast.eq.Get.of.Eq.fun (h := hprodR.symm)]
      have h2 : (s.drop ↑i).length ≤ 0 + 2 := by omega
      have hU : ((s.drop ↑i).take (0 + 2)).rotate 1 ++ (s.drop ↑i).drop (0 + 2) = s.drop ↑i := by
        rw [EqTake.of.LeLength h2, Drop.eq.Nil.of.LeLength h2]
        simp [EqRotate_1.of.LeLength_1 h]
      have hUtprod : (((s.drop ↑i).take (0 + 2)).rotate 1 ++ (s.drop ↑i).drop (0 + 2)).prod =
          (s.drop ↑i).prod := congrArg List.prod hU
      have ht1 : (s.drop ↑i).length = 1 := by
        simp only [List.length_drop] at h ⊢
        have := i.isLt
        omega
      have hrows : ∀ j : Fin (s.take ↑i).prod,
          (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (0 + 2)).data ≍
            (Function.splitAt X.data (↑i) j) := by
        intro j
        let row : NDArray α (s.drop ↑i) := ⟨Function.splitAt X.data (↑i) j⟩
        have hrow1 : row.permuteHead (s.drop ↑i).length ≃ row := by
          rw [ht1]
          exact Tensor.SEqPermuteHead_1.ndarray row
        have hrow : row.permuteHead (0 + 2) ≃ row :=
          (Tensor.SEqPermuteHeadS.of.LeLength.ndarray h2 row).trans hrow1
        refine ((SEq.is.SEqDataS.of.Eq.ndarray (A := row.permuteHead (0 + 2))
          (B := row) hU).mp hrow).2
      have hflat : (Function.flatten fun j =>
            (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (0 + 2)).data) ≍
          (Function.flatten fun j => Function.splitAt X.data (↑i) j) :=
        flatten_heq hrows hUtprod
      have hflatSEq : Function.SEq (Function.flatten fun j =>
            (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (0 + 2)).data)
          (Function.flatten fun j => Function.splitAt X.data (↑i) j) :=
        ⟨congrArg (fun n => (s.take ↑i).prod * n) hUtprod, hflat⟩
      have hAseq : Function.SEq (Function.flatten fun j =>
            (({ data := Function.splitAt X.data (↑i) j } : NDArray α (s.drop ↑i)).permuteHead (0 + 2)).data)
          X.data :=
        ⟨hflatSEq.1.trans (EqFlattenSplitAt.fun X.data ↑i).1,
          hflatSEq.2.trans (EqFlattenSplitAt.fun X.data ↑i).2⟩
      have hval := heq_fun_apply hAseq.2 hAseq.1 (Fin.cast hprodR t)
      simp only [GetElem.fin] at hval
      rw [hval]
      congr 1
    refine ⟨hdataL.1.trans hdataR.1.symm, hdataL.2.trans hdataR.2.symm⟩

private lemma permute_succ
  {s : List ℕ} {i : Fin s.length} {n : ℕ}
-- given
  (h : (s.drop i).length ≤ n + 1)
  (X : NDArray α s) :
-- imply
  X.permute i (n : ℤ) ≃ X.permute i ((n + 1 : ℕ) : ℤ) := by
-- proof
  cases n with
  | zero =>
    simpa using permute_succ_zero (s := s) (i := i) (by simpa using h) X
  | succ k =>
    have h2 : (s.drop i).length ≤ k + 2 := by simpa using h
    have hpos := permute_succ_pos (s := s) (i := i) (k := k) h2 X
    have hk : ((k + 1 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) := by omega
    rwa [hk]

@[path]
private lemma ndarray
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i + d ≥ s.length - 1)
  (X : NDArray α s) :
-- imply
  X.permute i d ≃ X.permute i (s.length - 1 - i : ℕ) := by
-- proof
  have h' : (i : ℕ) + d ≥ s.length - 1 := h
  have hlen : (s.drop (i : ℕ)).length = s.length - 1 - (i : ℕ) + 1 := by
    simp only [List.length_drop]
    omega
  have aux : ∀ k : ℕ,
      X.permute i ((s.length - 1 - (i : ℕ) + k : ℕ) : ℤ) ≃
        X.permute i ((s.length - 1 - (i : ℕ) : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hstep : X.permute i ((s.length - 1 - (i : ℕ) + k : ℕ) : ℤ) ≃
        X.permute i ((s.length - 1 - (i : ℕ) + k + 1 : ℕ) : ℤ) := by
        apply permute_succ
        omega
      refine hstep.symm.trans ih
  have hd : s.length - 1 - (i : ℕ) + (d - (s.length - 1 - (i : ℕ))) = d := by omega
  have hdi : ((s.length - 1 - (i : ℕ) : ℕ) : ℤ) + ((d - (s.length - 1 - (i : ℕ)) : ℕ) : ℤ) = (d : ℤ) := by
    rw [← Nat.cast_add, hd]
  rw [← hdi]
  exact aux (d - (s.length - 1 - (i : ℕ)))


-- created on 2025-10-29
-- updated on 2026-12-20
