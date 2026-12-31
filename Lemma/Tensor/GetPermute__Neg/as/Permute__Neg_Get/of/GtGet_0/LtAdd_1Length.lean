import Lemma.List.ProdDropTake_Add_1.eq.MulProdDrop_Add_1Get.Gt.GtLength
import Lemma.List.ProdTail.eq.MulProdTakeTailTake_Add_1_MulProdSDrop.Ge
import Lemma.List.TailPermute__Neg.eq.PermuteTail.of.Gt
import Lemma.List.TakeDropTake.eq.DropTake
import Lemma.Nat.DivMod_Mul.eq.ModDiv
import Lemma.Tensor.Get.of.Eq.GtLength_0
import Lemma.Tensor.GetPermuteTail.as.PermuteTailGet.of.GtGet_0.GtLength
import Lemma.Tensor.LengthPermute__Neg.eq.Get_0.of.Gt
import Lemma.Tensor.Permute__Neg.as.PermuteTail.of.Val.eq.SubLength_1
import Lemma.Tensor.SEqGetS.of.SEq.GtLength
import Lemma.Tensor.SEqPermute
open Bool Fin List Nat Tensor Vector Set
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length)
- [cast](?lemma=Tensor.GetPermute__Neg.eq.Cast_Permute__Neg_Get.of.GtGet_0.LtAdd_1Length)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {i k d : ℕ}
-- given
  (h_i : i + 1 < s.length)
  (h_k : k < s[0])
  (h_d : i ≥ d)
  (X : Tensor α s) :
-- imply
  (X.permute ⟨i + 1, h_i⟩ (-d)).get ⟨k, by rwa [LengthPermute__Neg.eq.Get_0.of.Gt (by simp; omega)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0]⟩).permute ⟨i, by simp; omega⟩ (-d) := by
-- proof
  have h_toNat := ToNatSub_Neg.eq.Add_1 d
  if h_d0 : d = 0 then
    subst h_d0
    simp
    have := SEqPermute (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0]⟩) ⟨i, by grind⟩
    symm
    apply this.trans
    apply SEqGetS.of.SEq.GtLength
    apply SEq_Permute
  else if h_i0 : i = s.length - 2 then
    have : NeZero d := ⟨h_d0⟩
    -- subst h_i0
    rw [@Tensor.Permute.eq.Ite (i := ⟨i, by grind⟩) (d := -d)]
    simp
    split_ifs with h_d0 h_pos h_pos
    ·
      omega
    ·
      omega
    ·
      apply SEq_Cast.of.SEq.Eq
      ·
        simp only [h_toNat]
        rw [Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 (by simp; omega)]
      ·
        rw [h_toNat]
        have := Permute__Neg.as.PermuteTail.of.Val.eq.SubLength_1 (by simp; omega) X (i := ⟨i + 1, h_i⟩) (d := d)
        have := SEqGetS.of.SEq.GtLength.fin (by rwa [LengthPermute__Neg.eq.Get_0.of.Gt (by grind)]) this (i := k)
        apply this.trans
        apply GetPermuteTail.as.PermuteTailGet.of.GtGet_0.GtLength _ h_k
        omega
    ·
      omega
  else
    rw [@Tensor.Permute.eq.Ite (i := ⟨i, by simp; omega⟩) (d := -d)]
    simp
    split_ifs with h_d0? h_i0 h_i_end
    repeat omega
    have := Permute.eq.Ite X ⟨i + 1, by grind⟩ (-d : ℤ)
    have h_i_ne : i + 1 ≠ s.length - 1 := by omega
    simp [h_d0, h_d0?, h_i_ne] at this
    have h_k' : k < (s.permute ⟨i + 1, by grind⟩ (-↑d))[0]'(by simp; grind) := by
      rwa [GetPermute__Neg.eq.Get_0.of.Gt (by simp; omega)]
    simp [Get.of.Eq.GtLength_0 (by simp; omega) this ⟨k, h_k'⟩]
    apply SEq.of.SEqDataS.Eq
    ·
      rw [TailPermute__Neg.eq.PermuteTail.of.Gt (by simp; omega)]
      simp
    ·
      simp
      rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨k, h_k'⟩)]
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      ·
        simp
      ·
        simp only [h_toNat]
        simp [Permute__Neg.eq.Append_AppendRotateDropTake]
        simp [Mul_Mul.eq.MulMul]
        repeat rw [EqMin.of.Le (by omega)]
        simp
      ·
        simp
        apply SEq.of.All_EqGetS.Eq.fin
        ·
          intro t
          have h_t := t.isLt
          rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          rw [GetCast.eq.Get.of.Eq.fin]
          ·
            simp [TailPermute__Neg.eq.PermuteTail.of.Gt (show (⟨i + 1, h_i⟩ : Fin s.length) > d by simp; omega)]
            simp at h_t
            rw [TailPermute__Neg.eq.PermuteTail.of.Gt (by simp; omega)] at h_t
            simp only [Permute__Neg.eq.Append_AppendRotateDropTake, ProdAppend.eq.MulProdS] at h_t
            simp at h_t
            rw [EqMin.of.Le (by omega)] at h_t
            have h_lt : t < ((s.tail.take (i + 1)).take ((s.tail.take (i + 1)).length - (1 - (-d : ℤ)).toNat) ++ ((s.tail.take (i + 1)).drop ((s.tail.take (i + 1)).length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ (s.tail.take (i + 1)).length - 1)).prod * (s.tail.drop (i + 1)).prod := by
              simp only [h_toNat]
              simp
              repeat rw [EqMin.of.Le (by omega)]
              repeat rw [SubAddS.eq.Sub]
              simpa
            let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_lt
            have h_q := q.isLt
            have h_r := r.isLt
            let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
            rw [TakeTake.eq.Take.of.Ge (by omega)] at h_t
            have h_lt : k * (s.tail.permute ⟨i, by grind⟩ (-d : ℤ)).prod + ↑t < ((s.take (i + 1 + 1)).take ((s.take (i + 1 + 1)).length - (1 - (-d : ℤ)).toNat) ++ ((s.take (i + 1 + 1)).drop ((s.take (i + 1 + 1)).length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ (s.take (i + 1 + 1)).length - 1)).prod * (s.drop (i + 1 + 1)).prod := by
              simp only [h_toNat]
              simp
              repeat rw [EqMin.of.Le (by omega)]
              repeat rw [SubAddS.eq.Sub]
              simp
              rw [TakeTake.eq.Take.of.Ge (by omega)]
              rw [show (i + 1 - d) = 1 + (i - d) by omega]
              rw [Drop_Add.eq.DropDrop (i := 1)]
              simp only [Drop_1.eq.Tail]
              rw [TailTake.eq.TakeTail]
              simp [Permute__Neg.eq.Append_AppendRotateDropTake]
              rw [EqMin.of.Le (by omega)]
              rw [TakeTake.eq.Take.of.Ge (by omega)]
              rw [MulMul.eq.Mul_Mul]
              rw [← TailTake.eq.TakeTail]
              rw [← Add.comm (a := 1)]
              rw [Prod.eq.Mul_ProdTail.of.GtLength_0 (s := (s.take (i - d + 1))) (by simp; omega)]
              rw [MulMul.eq.Mul_Mul]
              apply AddMul.lt.Mul.of.Lt.Lt
              ·
                rwa [GetTake.eq.Get.of.GtLengthTake (by simp; omega)]
              ·
                rw [TailTake.eq.TakeTail]
                rwa [Mul_Mul.eq.MulMul]
            let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
            have h_q' := q'.isLt
            have h_r' := r'.isLt
            simp only [ProdAppend.eq.MulProdS] at h_q h_q'
            let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
            repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
            unfold Tensor.permuteTail
            simp
            repeat rw [GetCast.eq.Get.of.Eq.fin]
            ·
              let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q
              have h_qₐ := qₐ.isLt
              have h_rₐ := rₐ.isLt
              let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
              let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
              have h_qₑ := qₑ.isLt
              have h_rₑ := rₑ.isLt
              simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_rₐ h_rₑ
              let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
              repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
              simp
              unfold Tensor.rotate
              simp
              repeat rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_rₐ
                have h_qₕ := qₕ.isLt
                have h_rₕ := rₕ.isLt
                let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.Lt_Mul h_rₑ
                have h_qᵢ := qᵢ.isLt
                have h_rᵢ := rᵢ.isLt
                let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
                repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
                repeat rw [GetTranspose.eq.Get.fin]
                repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (by grind) X (i := ⟨k, h_k⟩)]
                rw [GetCast.eq.Get.of.Eq.fin (by simp)]
                rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                apply congrArg
                simp only [h_toNat] at ⊢ h_qₐ_div h_rₐ_mod h_qₑ_div h_rₑ_mod h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod h_qₐ h_rₐ h_qₑ h_rₑ h_qₕ h_rₕ h_qᵢ h_rᵢ h_q' h_q
                simp at ⊢ h_qₐ_div h_rₐ_mod h_qₑ_div h_rₑ_mod h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod h_qₐ h_rₐ h_qₑ h_rₑ h_qₕ h_rₕ h_qᵢ h_rᵢ h_q' h_q
                simp [show (i + 1 + 1) ⊓ s.length = i + 1 + 1 by omega] at ⊢ h_qₑ_div h_rₑ_mod h_qᵢ_div h_rᵢ_mod h_qₑ h_rₑ h_qᵢ h_rᵢ h_q'
                simp [show (d ⊓ (i + 1)) = d by omega] at ⊢ h_qₑ_div h_rₑ_mod h_qᵢ_div h_rᵢ_mod h_qₑ h_rₑ h_qᵢ h_rᵢ h_q'
                simp [show (i + 1 + 1 - (i + 1 - d)) = d + 1 by omega] at ⊢ h_qᵢ_div h_rᵢ_mod h_qᵢ h_rᵢ
                simp [show (i + 1 - d + d) = i + 1 by omega]
                simp [show (i + 1) ⊓ (s.length - 1) = i + 1 by omega] at ⊢ h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod h_qₐ h_rₐ h_qₕ h_rₕ h_q
                simp [show (i + 1 - (i - d)) = d + 1 by omega] at ⊢ h_qₕ_div h_rₕ_mod h_qₕ h_rₕ
                simp [show (d ⊓ i) = d by omega] at ⊢ h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod h_qₐ h_rₐ h_qₕ h_rₕ h_q
                simp [show (i - d + d) = i by omega]
                simp [Permute__Neg.eq.Append_AppendRotateDropTake] at h_q'_div h_r'_mod
                simp [Mul_Mul.eq.MulMul] at h_q'_div h_r'_mod
                rw [DivAddMul.eq.Add_Div.of.Ne_0 (by omega)] at h_q'_div
                simp only [ProdRotate.eq.Prod] at h_qₐ_div h_rₐ_mod h_qₑ_div h_rₑ_mod h_q'_div h_q' h_q
                simp [h_q'_div] at h_qₑ_div h_rₑ_mod
                rw [MulMul.eq.Mul_Mul] at h_qₑ_div h_rₑ_mod
                simp [h_qₑ_div]
                simp [← TailTake.eq.TakeTail] at ⊢ h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod h_rₑ_mod
                rw [ProdTail.eq.MulProdTakeTail (s.take (i + 1 + 1)) (i - d)]
                rw [Mul_Mul.eq.MulMul]
                simp [show (i - d + 1) = i + 1 - d by omega]
                rw [DivAddMul.eq.Add_Div.of.Ne_0 (by grind)]
                simp [MulAdd.eq.AddMulS]
                simp [MulMul.eq.Mul_Mul]
                rw [← ProdTail.eq.MulProdTakeTailTake_Add_1_MulProdSDrop.Ge h_d]
                simp [AddAdd.eq.Add_Add]
                simp only [DropTail.eq.Drop] at h_r_mod h_q_div
                simp [h_r'_mod, h_r_mod]
                simp [Add_Add.eq.AddAdd]
                rw [show (i - d + 1) = i + 1 - d by omega] at h_qₕ_div h_rₕ_mod h_rₑ_mod
                rw [TakeDropTake.eq.DropTake (by omega)] at h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod
                rw [TakeTake.eq.Take.of.Ge (by omega)] at h_rₑ_mod
                simp [Mul_Mul.eq.MulMul] at h_rₑ_mod
                simp [h_rₐ_mod] at h_qₕ_div h_rₕ_mod
                simp [h_rₑ_mod] at h_qᵢ_div h_rᵢ_mod
                rw [show i + 1 - d = (i - d + 1) by omega] at h_qᵢ_div h_rᵢ_mod
                rw [ProdDropTake_Add_1.eq.MulProdDrop_Add_1Get.Gt.GtLength h_i (by omega)] at h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod
                simp [show (i - d + 1) = i + 1 - d by omega] at h_qₕ_div h_rₕ_mod
                rw [DivMod_Mul.eq.ModDiv] at h_qₕ_div h_qᵢ_div
                simp [h_q_div] at h_qₕ_div h_rₕ_mod h_qₐ_div h_rₐ_mod
                simp [h_qₕ_div, h_qᵢ_div]
                simp [h_rₕ_mod, h_rᵢ_mod]
                simp [show i + 1 - d = (i - d + 1) by omega]
                left
                simp [AddAdd.eq.Add_Add] at h_qₐ_div
                rw [h_qₐ_div]
              repeat rw [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS]
            repeat rw [ProdAppend.eq.MulProdS]
          ·
            simp only [h_toNat]
            simp [Permute__Neg.eq.Append_AppendRotateDropTake]
            simp [Mul_Mul.eq.MulMul]
            repeat rw [EqMin.of.Le (by omega)]
            simp
        ·
          simp only [h_toNat]
          simp
          rw [TailPermute__Neg.eq.PermuteTail.of.Gt (by simp; omega)]
          simp [Permute__Neg.eq.Append_AppendRotateDropTake]
          simp [Mul_Mul.eq.MulMul]
          repeat rw [EqMin.of.Le (by omega)]
          simp

@[path, cast]
private lemma ndarray
  {s : List ℕ}
  {i k d : ℕ}
-- given
  (h_i : i + 1 < s.length)
  (h_k : k < s[0])
  (h_d : i ≥ d)
  (X : NDArray α s) :
-- imply
  (X.permute ⟨i + 1, h_i⟩ (-d)).get ⟨k, by rwa [LengthPermute__Neg.eq.Get_0.of.Gt.ndarray (by simp; omega)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]⟩).permute ⟨i, by simp; omega⟩ (-d) := by
-- proof
  have cast_apply : ∀ {β : Type u_1} {n n' : ℕ} {h : n = n'} (v : Fin n → β) (i : Fin n'),
      cast (congrArg (fun n => Fin n → β) h) v i = v[Fin.cast h.symm i] := by
    intro β n n' h v i
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v i
  have cast_apply_any : ∀ {β : Type u_1} {n n' : ℕ} {hn : n = n'} (v : Fin n → β) (i : Fin n')
    (hp : (Fin n → β) = (Fin n' → β)),
      @cast (Fin n → β) (Fin n' → β) hp v i = v[Fin.cast hn.symm i] := by
    intro β n n' hn v i hp
    subst hn
    rfl
  have split_apply : ∀ {β : Type u_1} {s : List ℕ} {d : ℕ} (v : Fin s.prod → β)
    (i : Fin (s.take d).prod) (j : Fin (s.drop d).prod),
    have : i.val * (s.drop d).prod + j.val < s.prod := by
      rw [← s.prod_take_mul_prod_drop d]
      exact AddMul.lt.Mul i j
    Function.splitAt v d i j = v ⟨i.val * (s.drop d).prod + j.val, this⟩ := by
    intro β s d v i j h_lt
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v i j
  have flatten_apply : ∀ {β : Type u_1} {m n : ℕ} (i : Fin m) (j : Fin n)
    (v : Fin m → Fin n → β),
    Function.flatten v (finProdFinEquiv (i, j)) = v i j := by
    intro β m n i j v
    simp [Function.flatten]
  have flatten_apply_cast : ∀ {β : Type u_1} {m n N : ℕ} {h : N = m * n}
    (z : Fin N) (i : Fin m) (j : Fin n)
    (hz : z.val = i.val * n + j.val) (v : Fin m → Fin n → β),
    Function.flatten v (Fin.cast h z) = v i j := by
    intro β m n N h z i j hz v
    have h_idx : Fin.cast h z = finProdFinEquiv (i, j) := by
      apply Fin.ext
      simp [hz, Nat.mul_comm, Nat.add_comm]
    rw [h_idx]
    exact flatten_apply i j v
  have h_toNat := ToNatSub_Neg.eq.Add_1 d
  if h_d0 : d = 0 then
    subst h_d0
    simp
    have := SEqPermute.ndarray (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]⟩) ⟨i, by grind⟩
    symm
    apply this.trans
    apply SEqGetS.of.SEq.GtLength.ndarray
    apply SEq_Permute.ndarray
  else if h_i0 : i = s.length - 2 then
    have : NeZero d := ⟨h_d0⟩
    rw [@Tensor.Permute.eq.Ite.ndarray (i := ⟨i, by grind⟩) (d := -d)]
    simp
    split_ifs with h_d0 h_pos h_pos
    ·
      omega
    ·
      omega
    ·
      apply SEq_Cast.of.SEq.Eq
      ·
        simp only [h_toNat]
        rw [Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 (by simp; omega)]
      ·
        rw [h_toNat]
        have := Permute__Neg.as.PermuteTail.of.Val.eq.SubLength_1.ndarray (by simp; omega) X (i := ⟨i + 1, h_i⟩) (d := d)
        have := SEqGetS.of.SEq.GtLength.ndarray (by rwa [LengthPermute__Neg.eq.Get_0.of.Gt.ndarray (by grind)]) this (i := k)
        apply this.trans
        apply GetPermuteTail.as.PermuteTailGet.of.GtGet_0.GtLength.ndarray _ h_k
        omega
    ·
      omega
  else
    rw [@Tensor.Permute.eq.Ite.ndarray (i := ⟨i, by simp; omega⟩) (d := -d)]
    simp
    split_ifs with h_d0? h_i0 h_i_end
    repeat omega
    have h_ite := Permute.eq.Ite.ndarray X ⟨i + 1, by grind⟩ (-d : ℤ)
    have : i + 1 ≠ s.length - 1 := by omega
    simp [h_d0, h_d0?, this] at h_ite
    have h_k' : k < (s.permute ⟨i + 1, by grind⟩ (-↑d))[0]'(by simp; grind) := by
      rwa [GetPermute__Neg.eq.Get_0.of.Gt (by simp; omega)]
    have h_s1 : (s.permute ⟨i + 1, h_i⟩ (-↑d)).length > 0 := by simp; omega
    simp [Get.of.Eq.GtLength_0.ndarray h_s1 h_ite ⟨k, h_k'⟩]
    have h_shape : (s.permute ⟨i + 1, h_i⟩ (-↑d)).tail = s.tail.permute ⟨i, by simp; omega⟩ (-↑d) := by
      rw [TailPermute__Neg.eq.PermuteTail.of.Gt (by simp; omega)]
      simp
    apply SEq.of.SEqDataS.Eq.ndarray h_shape
    have htake := ProdTake_1.eq.Get_0.GtLength_0 h_s1 (s := s.permute ⟨i + 1, h_i⟩ (-↑d))
    let i₁ : Fin ((s.permute ⟨i + 1, h_i⟩ (-↑d)).take 1).prod := Fin.cast htake.symm ⟨k, h_k'⟩
    have h_split := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray
      (s := s.permute ⟨i + 1, h_i⟩ (-↑d)) (X := X.permute ⟨i + 1, h_i⟩ (-↑d)) h_s1 ⟨k, h_k'⟩
    simp only [GetElem.getElem] at h_split
    rw [← h_ite]
    rw [SEq.cast.comm (V := fun n => Fin n → α) h_split]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    · simp
    ·
      simp only [h_toNat]
      simp [Permute__Neg.eq.Append_AppendRotateDropTake]
      simp [Mul_Mul.eq.MulMul]
      repeat rw [EqMin.of.Le (by omega)]
      simp
    ·
      have h_n : ((s.permute ⟨i + 1, h_i⟩ (-↑d)).drop 1).prod = ((s.tail.take (i + 1)).take ((s.tail.take (i + 1)).length - (1 - (-d : ℤ)).toNat) ++ ((s.tail.take (i + 1)).drop ((s.tail.take (i + 1)).length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ (s.tail.take (i + 1)).length - 1)).prod * (s.tail.drop (i + 1)).prod := by
        simp only [h_toNat]
        simp
        rw [TailPermute__Neg.eq.PermuteTail.of.Gt (by simp; omega)]
        simp [Permute__Neg.eq.Append_AppendRotateDropTake]
        simp [Mul_Mul.eq.MulMul]
        repeat rw [EqMin.of.Le (by omega)]
        simp
      apply SEq.of.All_EqGetS.Eq.fun h_n
      ·
        intro t
        have h_t := t.isLt
        change Function.splitAt (X.permute ⟨i + 1, h_i⟩ (-↑d)).data 1 i₁ t = _
        rw [split_apply (s := s.permute ⟨i + 1, h_i⟩ (-↑d)) (d := 1) (X.permute ⟨i + 1, h_i⟩ (-↑d)).data i₁ t]
        rw [h_ite]
        dsimp only
        rw [cast_apply]
        swap
        ·
          simp only [h_toNat]
          simp [Permute__Neg.eq.Append_AppendRotateDropTake]
          simp [Mul_Mul.eq.MulMul]
          repeat rw [EqMin.of.Le (by omega)]
          simp
        simp only [GetElem.fin]
        have h_ltR : (t : ℕ) < ((s.tail.take (i + 1)).take ((s.tail.take (i + 1)).length - (1 - (-d : ℤ)).toNat) ++ ((s.tail.take (i + 1)).drop ((s.tail.take (i + 1)).length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ (s.tail.take (i + 1)).length - 1)).prod * (s.tail.drop (i + 1)).prod := by
          rwa [← h_n]
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_ltR
        have h_q := q.isLt
        have h_r := r.isLt
        let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        have h_tail_prod : ((s.permute ⟨i + 1, h_i⟩ (-↑d)).drop 1).prod = (s.tail.permute ⟨i, by simp; omega⟩ (-↑d)).prod := by
          rw [Drop_1.eq.Tail, h_shape]
        have h_tnat : (t : ℕ) < (s.tail.permute ⟨i, by simp; omega⟩ (-↑d)).prod := by
          rwa [← h_tail_prod]
        simp only [Permute__Neg.eq.Append_AppendRotateDropTake, ProdAppend.eq.MulProdS] at h_tnat
        simp at h_tnat
        rw [EqMin.of.Le (by omega)] at h_tnat
        rw [TakeTake.eq.Take.of.Ge (by omega)] at h_tnat
        have h_ltL : k * (s.tail.permute ⟨i, by grind⟩ (-d : ℤ)).prod + ↑t < ((s.take (i + 1 + 1)).take ((s.take (i + 1 + 1)).length - (1 - (-d : ℤ)).toNat) ++ ((s.take (i + 1 + 1)).drop ((s.take (i + 1 + 1)).length - (1 - (-d : ℤ)).toNat)).rotate ((1 - (-d : ℤ)).toNat ⊓ (s.take (i + 1 + 1)).length - 1)).prod * (s.drop (i + 1 + 1)).prod := by
          simp only [h_toNat]
          simp
          repeat rw [EqMin.of.Le (by omega)]
          repeat rw [SubAddS.eq.Sub]
          simp
          rw [TakeTake.eq.Take.of.Ge (by omega)]
          rw [show (i + 1 - d) = 1 + (i - d) by omega]
          rw [Drop_Add.eq.DropDrop (i := 1)]
          simp only [Drop_1.eq.Tail]
          rw [TailTake.eq.TakeTail]
          simp [Permute__Neg.eq.Append_AppendRotateDropTake]
          rw [EqMin.of.Le (by omega)]
          rw [TakeTake.eq.Take.of.Ge (by omega)]
          rw [MulMul.eq.Mul_Mul]
          rw [← TailTake.eq.TakeTail]
          rw [← Add.comm (a := 1)]
          rw [Prod.eq.Mul_ProdTail.of.GtLength_0 (s := (s.take (i - d + 1))) (by simp; omega)]
          rw [MulMul.eq.Mul_Mul]
          apply AddMul.lt.Mul.of.Lt.Lt
          ·
            rwa [GetTake.eq.Get.of.GtLengthTake (by simp; omega)]
          ·
            rw [TailTake.eq.TakeTail]
            rwa [Mul_Mul.eq.MulMul]
        let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_ltL
        have h_q' := q'.isLt
        have h_r' := r'.isLt
        simp only [ProdAppend.eq.MulProdS] at h_q h_q'
        let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        rw [flatten_apply_cast (h := h_n) (i := q) (j := r) (hz := h_qr)]
        rw [flatten_apply_cast (i := q') (j := r')]
        ·
          unfold NDArray.permuteTail
          dsimp only
          rw [cast_apply (h := by simp [List.prod_append])]
          rw [cast_apply (h := by simp [List.prod_append])]
          simp only [GetElem.fin]
          let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_q
          have h_qₐ := qₐ.isLt
          have h_rₐ := rₐ.isLt
          let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
          let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_q'
          have h_qₑ := qₑ.isLt
          have h_rₑ := rₑ.isLt
          simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_rₐ h_rₑ
          let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
          rw [flatten_apply_cast (i := qₑ) (j := rₑ) (hz := h_qₑrₑ)]
          rw [flatten_apply_cast (i := qₐ) (j := rₐ) (hz := h_qₐrₐ)]
          unfold NDArray.rotate
          dsimp only [Function.map]
          repeat rw [cast_apply_any]
          all_goals (try (simp [List.prod_append, Rotate.eq.AppendDrop__Take]; done))
          simp only [GetElem.fin]
          repeat rw [cast_apply_any]
          all_goals (try (simp [List.prod_append]; done))
          simp only [GetElem.fin]
          let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_rₐ
          have h_qₕ := qₕ.isLt
          have h_rₕ := rₕ.isLt
          let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
          let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.Lt_Mul h_rₑ
          have h_qᵢ := qᵢ.isLt
          have h_rᵢ := rᵢ.isLt
          let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
          rw [flatten_apply_cast (i := qᵢ) (j := rᵢ) (hz := by simpa using h_qᵢrᵢ)]
          rw [flatten_apply_cast (i := qₕ) (j := rₕ) (hz := by simpa using h_qₕrₕ)]
          simp only [Function.transpose]
          repeat rw [split_apply]
          have h0X : s.length > 0 := by omega
          let iX : Fin s[0] := ⟨k, h_k⟩
          have h_splitX := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray (s := s) (X := X) h0X iX
          simp only [GetElem.getElem] at h_splitX
          rw [SEq.cast.comm (V := fun n => Fin n → α) h_splitX]
          rw [cast_apply]
          swap
          ·
            simp
          simp only [GetElem.fin]
          rw [split_apply]
          apply congrArg X.data
          apply Fin.ext
          simp only [Fin.val_cast]
          have hiX : (iX : ℕ) = k := by simp [iX]
          rw [hiX]
          simp only [h_toNat] at ⊢ h_qₐ_div h_rₐ_mod h_qₑ_div h_rₑ_mod h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod h_qₐ h_rₐ h_qₑ h_rₑ h_qₕ h_rₕ h_qᵢ h_rᵢ h_q' h_q
          simp at ⊢ h_qₐ_div h_rₐ_mod h_qₑ_div h_rₑ_mod h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod h_qₐ h_rₐ h_qₑ h_rₑ h_qₕ h_rₕ h_qᵢ h_rᵢ h_q' h_q
          simp [show (i + 1 + 1) ⊓ s.length = i + 1 + 1 by omega] at ⊢ h_qₑ_div h_rₑ_mod h_qᵢ_div h_rᵢ_mod h_qₑ h_rₑ h_qᵢ h_rᵢ h_q'
          simp [show (d ⊓ (i + 1)) = d by omega] at ⊢ h_qₑ_div h_rₑ_mod h_qᵢ_div h_rᵢ_mod h_qₑ h_rₑ h_qᵢ h_rᵢ h_q'
          simp [show (i + 1 + 1 - (i + 1 - d)) = d + 1 by omega] at ⊢ h_qᵢ_div h_rᵢ_mod h_qᵢ h_rᵢ
          simp [show (i + 1 - d + d) = i + 1 by omega]
          simp [show (i + 1) ⊓ (s.length - 1) = i + 1 by omega] at ⊢ h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod h_qₐ h_rₐ h_qₕ h_rₕ h_q
          simp [show (i + 1 - (i - d)) = d + 1 by omega] at ⊢ h_qₕ_div h_rₕ_mod h_qₕ h_rₕ
          simp [show (d ⊓ i) = d by omega] at ⊢ h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod h_qₐ h_rₐ h_qₕ h_rₕ h_q
          simp [show (i - d + d) = i by omega]
          simp [Permute__Neg.eq.Append_AppendRotateDropTake] at h_q'_div h_r'_mod
          simp [Mul_Mul.eq.MulMul] at h_q'_div h_r'_mod
          rw [DivAddMul.eq.Add_Div.of.Ne_0 (by omega)] at h_q'_div
          simp only [ProdRotate.eq.Prod] at h_qₐ_div h_rₐ_mod h_qₑ_div h_rₑ_mod h_q'_div h_q' h_q
          simp [h_q'_div] at h_qₑ_div h_rₑ_mod
          rw [MulMul.eq.Mul_Mul] at h_qₑ_div h_rₑ_mod
          simp [h_qₑ_div]
          simp [← TailTake.eq.TakeTail] at ⊢ h_qₐ_div h_rₐ_mod h_qₕ_div h_rₕ_mod h_rₑ_mod
          rw [ProdTail.eq.MulProdTakeTail (s.take (i + 1 + 1)) (i - d)]
          rw [Mul_Mul.eq.MulMul]
          simp [show (i - d + 1) = i + 1 - d by omega]
          rw [DivAddMul.eq.Add_Div.of.Ne_0 (by grind)]
          simp [MulAdd.eq.AddMulS]
          simp [MulMul.eq.Mul_Mul]
          rw [← ProdTail.eq.MulProdTakeTailTake_Add_1_MulProdSDrop.Ge h_d]
          simp [AddAdd.eq.Add_Add]
          simp only [DropTail.eq.Drop] at h_r_mod h_q_div
          simp [h_r'_mod, h_r_mod]
          simp [Add_Add.eq.AddAdd]
          rw [show (i - d + 1) = i + 1 - d by omega] at h_qₕ_div h_rₕ_mod h_rₑ_mod
          rw [TakeDropTake.eq.DropTake (by omega)] at h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod
          rw [TakeTake.eq.Take.of.Ge (by omega)] at h_rₑ_mod
          simp [Mul_Mul.eq.MulMul] at h_rₑ_mod
          simp [h_rₐ_mod] at h_qₕ_div h_rₕ_mod
          simp [h_rₑ_mod] at h_qᵢ_div h_rᵢ_mod
          rw [show i + 1 - d = (i - d + 1) by omega] at h_qᵢ_div h_rᵢ_mod
          rw [ProdDropTake_Add_1.eq.MulProdDrop_Add_1Get.Gt.GtLength h_i (by omega)] at h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod
          simp [show (i - d + 1) = i + 1 - d by omega] at h_qₕ_div h_rₕ_mod
          rw [DivMod_Mul.eq.ModDiv] at h_qₕ_div h_qᵢ_div
          simp [h_q_div] at h_qₕ_div h_rₕ_mod h_qₐ_div h_rₐ_mod
          simp [h_qₕ_div, h_qᵢ_div]
          simp [h_rₕ_mod, h_rᵢ_mod]
          simp [show i + 1 - d = (i - d + 1) by omega]
          left
          simp [AddAdd.eq.Add_Add] at h_qₐ_div
          rw [h_qₐ_div]
        ·
          set tv : ℕ := (t : ℕ) with htv
          change i₁.val * ((s.permute ⟨i + 1, h_i⟩ (-↑d)).drop 1).prod + tv = q'.val * (s.drop (i + 1 + 1)).prod + r'.val
          have hi₁ : i₁.val = k := by simp [i₁]
          rwa [hi₁, h_tail_prod, htv]


-- created on 2025-12-02
-- updated on 2026-12-21
