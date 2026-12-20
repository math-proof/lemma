import Lemma.List.DropTail.eq.Drop
import Lemma.List.ProdTail.eq.MulProdTakeTail
import Lemma.Nat.DivAddMul.eq.AddDiv.of.Gt_0
import Lemma.Tensor.GetPermute.as.PermuteGet.of.GtGet_0.GtLength_1
import Lemma.Tensor.SEqGetS.of.SEq.GtLength
import Lemma.Tensor.SEqPermute
open Bool List Nat Tensor Vector Fin
set_option maxHeartbeats 200000


@[path]
private lemma main
  {s : List ℕ}
  {i k : ℕ}
-- given
  (h_i : i + 1 < s.length)
  (h_k : k < s[0])
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  (X.permute ⟨i + 1, by omega⟩ d).get ⟨k, by rwa [LengthPermute.eq.Get_0.of.GtVal_0 (by simp)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0]⟩).permute ⟨i, by simp; omega⟩ d := by
-- proof
  if h_d : d = 0 then
    subst h_d
    simp
    have := SEqPermute (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0]⟩) ⟨i, by grind⟩
    symm
    apply this.trans
    apply SEqGetS.of.SEq.GtLength
    apply SEq_Permute
  else if h_i0 : i = 0 then
    have : NeZero d := ⟨h_d⟩
    subst h_i0
    simp
    apply GetPermute.as.PermuteGet.of.GtGet_0.GtLength_1 _ h_k
  else
    rw [@Tensor.Permute.eq.Ite (i := ⟨i, by simp; omega⟩) (d := d)]
    simp
    split_ifs with h_d0 h_pos
    ·
      apply SEq.of.SEqDataS.Eq
      ·
        apply TailPermute.eq.PermuteTail.of.GtLength_Add_1 h_i
      ·
        simp
        rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (by simp; omega) (X.permute ⟨i + 1, h_i⟩ d) ⟨k, by rwa [GetPermute.eq.Get.of.Gt (by simp)]⟩]
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          simp
        ·
          rw [MulProdS.eq.ProdAppend]
          rw [Permute.eq.Append_AppendRotateTakeDrop]
        ·
          simp
          have h_prod : ((s.permute ⟨i + 1, h_i⟩ ↑d).drop 1).prod = (s.tail.take i).prod * (((s.tail.drop i).take (d + 1)).rotate 1 ++ (s.tail.drop i).drop (d + 1)).prod := by
            rw [MulProdS.eq.ProdAppend]
            apply congrArg
            have := Permute.eq.Append_AppendRotateTakeDrop (s := s.tail) (i := ⟨i, by grind⟩) (d := d)
            simp at this
            simp [← this]
            apply TailPermute.eq.PermuteTail.of.GtLength_Add_1 h_i
          apply SEq.of.All_EqGetS.Eq.fin h_prod
          intro t
          have h_t := t.isLt
          simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          have := h_t
          simp only [h_prod] at h_t
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
          let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
          have h_r := r.isLt
          simp only [ProdAppend.eq.MulProdS] at h_r
          simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
          unfold permuteHead
          simp [GetCast.eq.Get.of.Eq.fin]
          rw [@Tensor.Permute.eq.Ite (i := ⟨i + 1, by omega⟩) (d := d)]
          simp
          split_ifs with h_d0
          ·
            omega
          ·
            simp
            have h_lt : k * (s.permute ⟨i + 1, h_i⟩ ↑d).tail.prod + ↑t < (s.take (i + 1)).prod * (((s.drop (i + 1)).take (d + 1)).rotate 1 ++ (s.drop (i + 1)).drop (d + 1)).prod := by
              rw [MulProdS.eq.ProdAppend]
              have h_permute := Permute.eq.Append_AppendRotateTakeDrop (s := s) (i := ⟨i + 1, by grind⟩) (d := d)
              simp at h_permute
              simp [← h_permute]
              apply LtAddMul.of.Lt.Lt.Eq _ h_k
              ·
                simp at this
                exact this
              ·
                rw [Prod.eq.Mul_ProdTail.of.GtLength_0]
                ·
                  rw [GetPermute.eq.Get.of.Gt]
                  simp
                ·
                  simp
                  omega
            rw [GetCast.eq.Get.of.Eq.fin]
            ·
              obtain ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
              have h_r' := r'.isLt
              simp only [ProdAppend.eq.MulProdS] at h_r'
              let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
              let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
              have h_qₐ := qₐ.isLt
              simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₐ
              repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
              unfold Tensor.permuteHead Tensor.rotate
              simp
              repeat rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
                let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                have h_qₑ := qₑ.isLt
                simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₑ
                let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_qₐ
                let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
                rw [GetTranspose.eq.Get.fin]
                repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨k, by grind⟩) (by omega)]
                simp
                repeat rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.Lt_Mul h_qₑ
                  let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
                  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qᵢrᵢ]
                  rw [GetTranspose.eq.Get.fin]
                  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  apply congrArg
                  simp
                  conv_rhs =>
                    rw [Add_Add.eq.AddAdd]
                    arg 1
                    rw [Add.comm]
                  rw [AddAdd.eq.Add_Add (a := q * (s.drop (i + 1)).prod)]
                  simp only [DropTail.eq.Drop] at h_q_div h_r_mod
                  simp only [← Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0 (show (s.drop (i + 1)).length > 0 by simp; omega)] at h_q_div h_q'_div h_r_mod h_r'_mod
                  rw [ProdPermute.eq.Prod] at h_q_div h_q'_div h_r_mod h_r'_mod
                  rw [TailPermute.eq.PermuteTail.of.GtLength_Add_1 (by simp; omega)] at h_q'_div h_r'_mod
                  rw [ProdPermute.eq.Prod] at h_q'_div h_r'_mod
                  rw [ProdTail.eq.MulProdTakeTail (d := i), Mul_Mul.eq.MulMul] at h_q'_div h_r'_mod
                  rw [ProdRotate.eq.Prod, MulProdS.eq.ProdAppend] at h_r'
                  simp at h_r'
                  rw [DivAddMul.eq.AddDiv.of.Gt_0 (by omega)] at h_q'_div
                  simp [h_q'_div, h_q_div]
                  rw [MulAdd.eq.AddMulS]
                  simp [AddAdd.eq.Add_Add]
                  rw [MulMul.eq.Mul_Mul]
                  simp [← ProdTail.eq.MulProdTakeTail]
                  simp at h_rₑ_mod h_rₐ_mod h_r'_mod h_r_mod h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod h_qₐ_div h_qₑ_div
                  have h_rₐₑ_eq : rₐ.val = rₑ.val := by grind
                  have h_qₕᵢ_eq : qₕ.val = qᵢ.val := by grind
                  have h_rₕᵢ_eq : rₕ.val = rᵢ.val := by grind
                  simp [h_rₐₑ_eq, h_qₕᵢ_eq, h_rₕᵢ_eq]
                ·
                  simp
                ·
                  rw [MulProdS.eq.ProdAppend]
                  rw [Rotate.eq.AppendDrop__Take]
              ·
                rw [MulProdS.eq.ProdAppend]
                rw [Rotate.eq.AppendDrop__Take]
              ·
                rw [MulProdS.eq.ProdAppend]
            ·
              rw [MulProdS.eq.ProdAppend]
              rw [Permute.eq.Append_AppendRotateTakeDrop]
    repeat omega

@[path]
private lemma ndarray
  {s : List ℕ}
  {i k : ℕ}
-- given
  (h_i : i + 1 < s.length)
  (h_k : k < s[0])
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  (X.permute ⟨i + 1, by omega⟩ d).get ⟨k, by rwa [LengthPermute.eq.Get_0.of.GtVal_0.ndarray (by simp)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]⟩).permute ⟨i, by simp; omega⟩ d := by
-- proof
  have cast_apply : ∀ {β : Type u_1} {n n' : ℕ} (h : n = n') (v : Fin n → β) (i : Fin n'),
      cast (congrArg (fun n => Fin n → β) h) v i = v[Fin.cast h.symm i] := by
    intro β n n' h v i
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v i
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
  if h_d : d = 0 then
    subst h_d
    simp
    have := SEqPermute.ndarray (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]⟩) ⟨i, by grind⟩
    symm
    apply this.trans
    apply SEqGetS.of.SEq.GtLength.ndarray
    apply SEq_Permute.ndarray
  else if h_i0 : i = 0 then
    have : NeZero d := ⟨h_d⟩
    subst h_i0
    simp
    apply GetPermute.as.PermuteGet.of.GtGet_0.GtLength_1.ndarray _ h_k
  else
    rw [@Permute.eq.Ite.ndarray (i := ⟨i, by simp; omega⟩) (d := d)]
    simp
    split_ifs with h_d0 h_pos
    ·
      apply SEq.of.SEqDataS.Eq.ndarray
      · apply TailPermute.eq.PermuteTail.of.GtLength_Add_1 h_i
      ·
        simp
        have h_split := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray (by simp; omega)
          (X.permute ⟨i + 1, h_i⟩ d) ⟨k, by rwa [GetPermute.eq.Get.of.Gt (by simp)]⟩
        simp only [GetElem.getElem] at h_split
        rw [SEq.cast.comm (V := fun n => Fin n → α) h_split]
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        · simp [List.tail]
        ·
          rw [MulProdS.eq.ProdAppend]
          rw [Permute.eq.Append_AppendRotateTakeDrop]
        ·
          have h_prod : ((s.permute ⟨i + 1, h_i⟩ ↑d).drop 1).prod = (s.tail.take i).prod * (((s.tail.drop i).take (d + 1)).rotate 1 ++ (s.tail.drop i).drop (d + 1)).prod := by
            rw [MulProdS.eq.ProdAppend]
            apply congrArg
            have := Permute.eq.Append_AppendRotateTakeDrop (s := s.tail) (i := ⟨i, by grind⟩) (d := d)
            simp at this
            simp [← this]
            apply TailPermute.eq.PermuteTail.of.GtLength_Add_1 h_i
          apply SEq.of.All_EqGetS.Eq.fun h_prod
          intro t
          have h_t := t.isLt
          have := h_t
          simp only [h_prod] at h_t
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
          let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
          have h_r := r.isLt
          simp only [ProdAppend.eq.MulProdS] at h_r
          have h_i₀ : k < ((s.permute ⟨i + 1, h_i⟩ ↑d).take 1).prod := by
            rw [ProdTake_1.eq.Get_0.of.GtLength_0 (by simp; omega)]
            rwa [GetPermute.eq.Get.of.Gt (by simp)]
          let i₀ : Fin ((s.permute ⟨i + 1, h_i⟩ ↑d).take 1).prod := ⟨k, h_i₀⟩
          change Function.splitAt (X.permute ⟨i + 1, h_i⟩ ↑d).data 1 i₀ t = _
          rw [split_apply (s := s.permute ⟨i + 1, h_i⟩ ↑d) (d := 1)
            (X.permute ⟨i + 1, h_i⟩ ↑d).data i₀ t]
          simp only [GetElem.fin]
          rw [flatten_apply_cast h_prod t q r (by simpa using h_qr)]
          unfold NDArray.permuteHead NDArray.rotate
          rw [@Permute.eq.Ite.ndarray (i := ⟨i + 1, by omega⟩) (d := d)]
          simp
          split_ifs
          dsimp only
          have h_lt : k * (s.permute ⟨i + 1, h_i⟩ ↑d).tail.prod + ↑t < (s.take (i + 1)).prod * (((s.drop (i + 1)).take (d + 1)).rotate 1 ++ (s.drop (i + 1)).drop (d + 1)).prod := by
            rw [MulProdS.eq.ProdAppend]
            have h_permute := Permute.eq.Append_AppendRotateTakeDrop (s := s) (i := ⟨i + 1, by grind⟩) (d := d)
            simp at h_permute
            simp [← h_permute]
            apply LtAddMul.of.Lt.Lt.Eq _ h_k
            ·
              simp at this
              exact this
            ·
              rw [Prod.eq.Mul_ProdTail.of.GtLength_0]
              ·
                rw [GetPermute.eq.Get.of.Gt]
                simp
              ·
                simp
                omega
          rw [cast_apply]
          ·
            obtain ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
            let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
            have h_r' := r'.isLt
            simp only [ProdAppend.eq.MulProdS] at h_r'
            let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_r
            let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
            have h_qₐ := qₐ.isLt
            simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₐ
            let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_r'
            let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
            have h_qₑ := qₑ.isLt
            simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₑ
            let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.Lt_Mul h_qₑ
            let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
            let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_qₐ
            let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
            simp only [GetElem.fin]
            rw [flatten_apply_cast (i := q') (j := r') (hz := by simpa using h_q'r')]
            unfold NDArray.permuteHead NDArray.rotate
            dsimp only
            rw [cast_apply]
            ·
              rw [cast_apply]
              ·
                simp only [GetElem.fin]
                rw [flatten_apply_cast (i := qₑ) (j := rₑ) (hz := by simpa using h_qₑrₑ)]
                rw [flatten_apply_cast (i := qₐ) (j := rₐ) (hz := by simpa using h_qₐrₐ)]
                rw [cast_apply]
                ·
                  simp only [GetElem.fin]
                  rw [cast_apply]
                  ·
                    simp only [GetElem.fin]
                    rw [flatten_apply_cast (i := qᵢ) (j := rᵢ) (hz := by simpa using h_qᵢrᵢ)]
                    rw [cast_apply]
                    ·
                      simp only [GetElem.fin]
                      rw [flatten_apply_cast (i := qₕ) (j := rₕ) (hz := by simpa using h_qₕrₕ)]
                      simp only [Function.transpose]
                      repeat rw [split_apply]
                      have h_get_split := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray (α := α) (X := X) (i := ⟨k, h_k⟩) (by omega)
                      simp only [GetElem.getElem] at h_get_split
                      rw [SEq.cast.comm (V := fun n => Fin n → α) h_get_split]
                      rw [cast_apply (h := by rw [List.drop_one])]
                      ·
                        simp only [GetElem.fin]
                        rw [split_apply]
                        simp only [Fin.val_cast]
                        apply congrArg X.data
                        apply Fin.ext
                        simp
                        conv_rhs =>
                          rw [Add_Add.eq.AddAdd]
                          arg 1
                          rw [Add.comm]
                        rw [AddAdd.eq.Add_Add (a := q * (s.drop (i + 1)).prod)]
                        simp only [DropTail.eq.Drop] at h_q_div h_r_mod
                        simp only [← Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0 (show (s.drop (i + 1)).length > 0 by simp; omega)] at h_q_div h_q'_div h_r_mod h_r'_mod
                        rw [ProdPermute.eq.Prod] at h_q_div h_q'_div h_r_mod h_r'_mod
                        rw [TailPermute.eq.PermuteTail.of.GtLength_Add_1 (by simp; omega)] at h_q'_div h_r'_mod
                        rw [ProdPermute.eq.Prod] at h_q'_div h_r'_mod
                        rw [ProdTail.eq.MulProdTakeTail (d := i), Mul_Mul.eq.MulMul] at h_q'_div h_r'_mod
                        rw [ProdRotate.eq.Prod, MulProdS.eq.ProdAppend] at h_r'
                        simp at h_r'
                        rw [DivAddMul.eq.AddDiv.of.Gt_0 (by omega)] at h_q'_div
                        simp [h_q'_div, h_q_div]
                        rw [MulAdd.eq.AddMulS]
                        simp [AddAdd.eq.Add_Add]
                        rw [MulMul.eq.Mul_Mul]
                        simp [← ProdTail.eq.MulProdTakeTail]
                        simp at h_rₑ_mod h_rₐ_mod h_r'_mod h_r_mod h_qₕ_div h_rₕ_mod h_qᵢ_div h_rᵢ_mod h_qₐ_div h_qₑ_div
                        have h_rₐₑ_eq : rₐ.val = rₑ.val := by grind
                        have h_qₕᵢ_eq : qₕ.val = qᵢ.val := by grind
                        have h_rₕᵢ_eq : rₕ.val = rᵢ.val := by grind
                        simp [h_rₐₑ_eq, h_qₕᵢ_eq, h_rₕᵢ_eq]
                    · simp [Rotate.eq.AppendDrop__Take]
                  · simp [List.prod_append]
                · simp [Rotate.eq.AppendDrop__Take]
              · simp [List.prod_append]
            · simp [List.prod_append]
          ·
            rw [MulProdS.eq.ProdAppend]
            rw [Permute.eq.Append_AppendRotateTakeDrop]
    all_goals omega


-- created on 2025-11-02
-- updated on 2026-12-20
