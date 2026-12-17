import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.ProdPermute.eq.Prod
import Lemma.List.ProdTake_1.eq.Get_0.of.GtLength_0
import Lemma.List.TailPermute.eq.PermuteTail.of.GtLength_Add_1
import Lemma.Nat.Div.eq.Zero.of.Lt
import Lemma.Nat.DivAddMul.eq.Add_Div.of.Gt_0
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.LtAddMul.of.Lt.Lt.Eq
import Lemma.Tensor.DataGet.as.GetSplitAtData.of.GtLength_0
import Lemma.Tensor.LengthPermute.eq.Get_0.of.GtVal_0
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool List Nat Tensor Vector Fin Set
set_option maxHeartbeats 200000


@[path]
private lemma main
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {k : ℕ}
-- given
  (h : s.length > 1)
  (h_k : k < s[0])
  (X : Tensor α s) :
-- imply
  (X.permute ⟨1, by omega⟩ d).get ⟨k, by rwa [LengthPermute.eq.Get_0.of.GtVal_0 (by simp)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0]⟩).permute ⟨0, by simp; omega⟩ d := by
-- proof
  rw [@Tensor.Permute.eq.Ite (i := ⟨0, by simp; omega⟩) (d := d)]
  simp
  have h_d := NeZero.pos d
  split_ifs with h_d0
  ·
    omega
  ·
    apply SEq_Cast.of.SEq.Eq
    ·
      rw [Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0]
    ·
      unfold permuteHead
      simp
      apply SEq.of.SEqDataS.Eq
      ·
        rw [TailPermute.eq.PermuteTail.of.GtLength_Add_1 h]
        rw [Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0]
      ·
        simp
        rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (by simp; omega) (X.permute ⟨1, h⟩ d) ⟨k, by rwa [GetPermute.eq.Get.of.Gt (by simp)]⟩]
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          simp
        ·
          rw [MulProdS.eq.ProdAppend]
        ·
          simp
          have h_prod : ((s.permute ⟨1, h⟩ ↑d).drop 1).prod = ((s.tail.take (d + 1)).rotate 1).prod * (s.tail.drop (d + 1)).prod := by
            simp [TailPermute.eq.PermuteTail.of.GtLength_Add_1 h]
            simp [Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0]
          apply SEq.of.All_EqGetS.Eq.fin h_prod
          intro t
          have h_t := t.isLt
          simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
          have := h_t
          simp only [h_prod] at h_t
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_t
          have h_q := q.isLt
          simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_q
          let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
          have h_r := r.isLt
          simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
          rw [@Tensor.Permute.eq.Ite (i := ⟨1, by omega⟩) (d := d)]
          simp
          split_ifs with h_d0
          ·
            omega
          ·
            simp
            have h_lt : k * (s.permute ⟨1, h⟩ d).tail.prod + t < (s.take 1).prod * (((s.drop 1).take (d + 1)).rotate 1 ++ (s.drop 1).drop (d + 1)).prod := by
              rw [MulProdS.eq.ProdAppend]
              have h_permute := Permute.eq.Append_AppendRotateTakeDrop (s := s) (i := ⟨1, by grind⟩) (d := d)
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
              let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.of.Lt_Mul h_lt
              let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
              have h_r' := r'.isLt
              simp only [ProdAppend.eq.MulProdS] at h_r'
              rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
              unfold Tensor.permuteHead Tensor.rotate
              simp [GetCast.eq.Get.of.Eq.fin]
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.of.Lt_Mul h_r'
                let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                have h_qₑ := qₑ.isLt
                simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₑ
                let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.of.Lt_Mul h_q
                let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
                rw [GetTranspose.eq.Get.fin]
                repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                rw [DataGet.eq.Cast_GetSplitAtData.of.GtLength_0.fin (i := ⟨k, by grind⟩) (by omega)]
                simp
                repeat rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.of.Lt_Mul h_qₑ
                  let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
                  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qᵢrᵢ]
                  rw [GetTranspose.eq.Get.fin]
                  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  apply congrArg
                  simp
                  rw [TailPermute.eq.PermuteTail.of.GtLength_Add_1 (by omega)] at h_q'_div h_r'_mod
                  simp only [ProdAppend.eq.MulProdS] at h_q'_div h_r'_mod
                  simp only [ProdRotate.eq.Prod, ← Prod.eq.MulProdS] at h_q'_div h_r' h_r'_mod
                  simp [ProdPermute.eq.Prod] at h_q'_div h_r'_mod
                  simp at h_r'
                  rw [DivAddMul.eq.Add_Div.of.Gt_0 (by omega)] at h_q'_div
                  rw [ProdRotate.eq.Prod, ← Prod.eq.MulProdS] at h_t
                  simp [Div.eq.Zero.of.Lt h_t] at h_q'_div
                  simp [EqMod.of.Lt h_t] at h_r'_mod
                  simp at h_rₑ_mod h_r_mod h_q_div h_qₑ_div h_rₕ_mod h_rᵢ_mod h_qᵢ_div
                  have h_r_eq : rₑ = r.val := by grind
                  have h_rₕᵢ_eq : rₕ.val = rᵢ.val := by grind
                  have h_qₕᵢ_eq : qₕ.val = qᵢ.val := by grind
                  simp [h_q'_div, h_r_eq, h_rₕᵢ_eq, h_qₕᵢ_eq]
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
              rw [Permute.eq.Append_AppendRotateTakeDrop]

@[path]
private lemma ndarray
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {k : ℕ}
-- given
  (h : s.length > 1)
  (h_k : k < s[0])
  (X : NDArray α s) :
-- imply
  (X.permute ⟨1, by omega⟩ d).get ⟨k, by rwa [LengthPermute.eq.Get_0.of.GtVal_0.ndarray (by simp)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]⟩).permute ⟨0, by simp; omega⟩ d := by
-- proof
  have cast_apply : ∀ {β : Type u_1} {n n' : ℕ} (h : n = n') (v : Fin n → β) (i : Fin n'),
      cast (congrArg (fun n => Fin n → β) h) v i = v (Fin.cast h.symm i) := by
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
      rw [← List.prod_take_mul_prod_drop s d]
      exact AddMul.lt.Mul i j
    Function.splitAt v d i j = v ⟨i.val * (s.drop d).prod + j.val, h_lt⟩ := by
    intro β s d v i j h_lt
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v i j
  have flatten_apply : ∀ {β : Type u_1} {m n : ℕ} (i : Fin m) (j : Fin n)
    (v : Fin m → Fin n → β),
    Function.flatten v (finProdFinEquiv (i, j)) = v i j := by
    intro β m n i j v
    simp [Function.flatten]
  have transpose_apply : ∀ {m n : ℕ} (v : Fin m → Fin n → α) (i : Fin n) (j : Fin m),
      Matrix.transpose v i j = v j i := by
    intro m n v i j
    exact GetTranspose.eq.Get.fun v j i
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
  rw [@Permute.eq.Ite.ndarray (i := ⟨0, by simp; omega⟩) (d := d)]
  simp
  have h_d := NeZero.pos d
  split_ifs with h_d0
  ·
    omega
  ·
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    let d := e + 1
    apply SEq_Cast.of.SEq.Eq
    ·
      rw [Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0]
    ·
      unfold NDArray.permuteHead
      simp
      apply SEq.of.SEqDataS.Eq.ndarray
      ·
        have hcast : ((e + 1 : ℕ) : ℤ) = (↑e + 1 : ℤ) := by push_cast; rfl
        rw [← hcast]
        rw [TailPermute.eq.PermuteTail.of.GtLength_Add_1 h]
        rw [Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0]
      ·
        have h_kp : k < ((s.permute ⟨1, h⟩ (↑e + 1)).take 1).prod := by
          rw [ProdTake_1.eq.Get_0.of.GtLength_0 (by simp; omega)]
          have hget := GetPermute.eq.Get.of.Gt (s := s) (i := ⟨1, h⟩) (j := 0) (by simp) (e + 1)
          simp only [Int.natCast_add, Int.natCast_one] at hget
          rwa [hget]
        have h_split := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray (by simp; omega)
          (X.permute ⟨1, h⟩ (↑e + 1)) ⟨k, by rwa [← ProdTake_1.eq.Get_0.of.GtLength_0 (s := s.permute ⟨1, h⟩ (↑e + 1)) (by simp; omega)]⟩
        simp only [GetElem.getElem] at h_split
        rw [SEq.cast.comm (V := fun n => Fin n → α) h_split]
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          simp [List.tail]
        ·
          rw [MulProdS.eq.ProdAppend]
        ·
          have h_prod : ((s.permute ⟨1, h⟩ ↑d).drop 1).prod = ((s.tail.take (d + 1)).rotate 1).prod * (s.tail.drop (d + 1)).prod := by
            simp [TailPermute.eq.PermuteTail.of.GtLength_Add_1 h]
            simp [Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0]
          apply SEq.of.All_EqGetS.Eq.fun h_prod
          intro t
          have h_t := t.isLt
          have := h_t
          simp only [h_prod] at h_t
          let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_t
          have h_q := q.isLt
          simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_q
          let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
          have h_r := r.isLt
          let i₀ : Fin ((s.permute ⟨1, h⟩ d).take 1).prod := ⟨k, h_kp⟩
          change Function.splitAt (X.permute ⟨1, h⟩ d).data 1 i₀ t = _
          rw [split_apply (s := s.permute ⟨1, h⟩ d) (d := 1)
            (X.permute ⟨1, h⟩ d).data i₀ t]
          rw [@Permute.eq.Ite.ndarray (i := ⟨1, by omega⟩) (d := (d : ℤ))]
          have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast h_d.ne'
          have hdpos : (d : ℤ) > 0 := by exact_mod_cast h_d
          split_ifs with h_d0 h_dpos
          · exact (hd0 h_d0).elim
          · exact h_dpos.elim
          ·
            have h_lt_drop : k * ((s.permute ⟨1, h⟩ d).drop 1).prod + t < (s.take 1).prod * (((s.drop 1).take (d + 1)).rotate 1 ++ (s.drop 1).drop (d + 1)).prod := by
              rw [MulProdS.eq.ProdAppend]
              have h_permute := Permute.eq.Append_AppendRotateTakeDrop (s := s) (i := ⟨1, by grind⟩) (d := d)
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
            have h_shape : (s.permute ⟨1, h⟩ d).prod = (s.take 1).prod * (((s.drop 1).take (d + 1)).rotate 1 ++ (s.drop 1).drop (d + 1)).prod :=
                ProdPermute.eq.MulProd_ProdAppend ⟨1, h⟩ d
            have h_idx : k * ((s.permute ⟨1, h⟩ d).drop 1).prod + t.val < (s.permute ⟨1, h⟩ d).prod := by
              rwa [h_shape]
            let i_flat : Fin (s.permute ⟨1, h⟩ d).prod := ⟨k * ((s.permute ⟨1, h⟩ d).drop 1).prod + t, h_idx⟩
            let m' := (s.take 1).prod
            let n' := (((s.drop 1).take (d + 1)).rotate 1 ++ (s.drop 1).drop (d + 1)).prod
            let V : Fin m' → Fin n' → α := fun j l =>
              (NDArray.permuteHead (s := s.drop 1)
                (X := ⟨Function.splitAt X.data 1 j⟩) (d + 1)).data
                (Fin.cast (by simp only [n', List.prod_append]) l)
            let F : Fin (m' * n') → α := V.flatten
            change (cast (congrArg (fun n => Fin n → α) h_shape.symm) F) i_flat = _
            rw [cast_apply h_shape.symm F i_flat]
            change F ⟨k * ((s.permute ⟨1, h⟩ d).drop 1).prod + t, by rwa [← h_shape]⟩ = _
            obtain ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.of.Lt_Mul h_lt_drop
            have h_qr' : k * ((s.permute ⟨1, h⟩ d).drop 1).prod + ↑t =
                ↑q' * n' + ↑r' := by
              exact h_q'r'
            change V.flatten ⟨k * ((s.permute ⟨1, h⟩ d).drop 1).prod + t, by rwa [← h_shape]⟩ = _
            rw [flatten_apply_add q' r' h_qr' h_lt_drop V]
            ·
              let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
              have h_r' := r'.isLt
              simp only [ProdAppend.eq.MulProdS] at h_r'
              dsimp only [V]
              unfold NDArray.permuteHead NDArray.rotate Function.transpose
              dsimp only [d]
              simp only [GetElem.fin]
              have h_rotL : (((s.drop 1).take (d + 1)).rotate 1).prod =
                  (((s.drop 1).take (d + 1)).drop (1 % ((s.drop 1).take (d + 1)).length)).prod *
                  (((s.drop 1).take (d + 1)).take (1 % ((s.drop 1).take (d + 1)).length)).prod := by
                rw [Rotate.eq.AppendDrop__Take, List.prod_append]
              have h_rotR : ((s.tail.take (d + 1)).rotate 1).prod =
                  ((s.tail.take (d + 1)).drop (1 % (s.tail.take (d + 1)).length)).prod *
                  ((s.tail.take (d + 1)).take (1 % (s.tail.take (d + 1)).length)).prod := by
                rw [Rotate.eq.AppendDrop__Take, List.prod_append]
              have h_drop_tail : (s.drop 1).prod = s.tail.prod :=
                congrArg List.prod (Tail.eq.Drop_1 s).symm
              simp only [cast_apply, List.prod_append]
              ·
                let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.of.Lt_Mul h_r'
                let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
                have h_qₑ := qₑ.isLt
                simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₑ
                let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.of.Lt_Mul h_q
                let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
                repeat rw [flatten_apply_add (by assumption) (by assumption) (by assumption) _]
                have h_get_split := DataGet.as.GetSplitAtData.of.GtLength_0.ndarray (α := α) (X := X) (i := ⟨k, h_k⟩) (by omega)
                simp only [GetElem.getElem] at h_get_split
                rw [SEq.cast.comm (V := fun n => Fin n → α) h_get_split]
                all_goals try simp only [cast_apply, h_rotR, h_rotL]
                ·
                  let ⟨qᵢ, rᵢ, h_qᵢrᵢ⟩ := Any_Eq_AddMul.of.Lt_Mul h_qₑ
                  let ⟨h_qᵢ_div, h_rᵢ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qᵢrᵢ
                  repeat rw [cast_apply']
                  simp only [Function.comp_apply]
                  all_goals try exact h_drop_tail
                  have hcast_collapse : ∀ {k n m : ℕ} {h1 : k = n} {h2 : n = m} {h3 : k = m}
                      (z : Fin k), Fin.cast h3 z = Fin.cast h2 (Fin.cast h1 z) := by
                    intro k n m h1 h2 h3 z
                    apply Fin.ext
                    rfl
                  rw [← hcast_collapse (h3 := h_rotL) qₑ]
                  rw [flatten_apply_cast h_rotL qₑ qᵢ rᵢ h_qᵢrᵢ]
                  rw [← hcast_collapse (h3 := h_rotR) q]
                  rw [flatten_apply_cast h_rotR q qₕ rₕ h_qₕrₕ]
                  repeat rw [split_apply]
                  have h_prod_drop_tail : ((s.permute ⟨1, h⟩ d).drop 1).prod =
                      (s.permute ⟨1, h⟩ d).tail.prod :=
                    congrArg List.prod (Tail.eq.Drop_1 (s.permute ⟨1, h⟩ d)).symm
                  have h_num : k * ((s.permute ⟨1, h⟩ d).drop 1).prod + (t : ℕ) =
                      k * (s.permute ⟨1, h⟩ d).tail.prod + t :=
                    congrArg (fun n : ℕ => k * n + (t : ℕ)) h_prod_drop_tail
                  replace h_q'_div := h_num ▸ h_q'_div
                  replace h_r'_mod := h_num ▸ h_r'_mod
                  rw [TailPermute.eq.PermuteTail.of.GtLength_Add_1 (by omega)] at h_q'_div h_r'_mod
                  simp only [ProdAppend.eq.MulProdS] at h_q'_div h_r'_mod
                  simp only [ProdRotate.eq.Prod, ← Prod.eq.MulProdS] at h_q'_div h_r' h_r'_mod
                  simp [ProdPermute.eq.Prod] at h_q'_div h_r'_mod
                  simp at h_r'
                  rw [DivAddMul.eq.Add_Div.of.Gt_0 (by omega)] at h_q'_div
                  rw [ProdRotate.eq.Prod, ← Prod.eq.MulProdS] at h_t
                  simp [Div.eq.Zero.of.Lt h_t] at h_q'_div
                  simp [EqMod.of.Lt h_t] at h_r'_mod
                  simp at h_rₑ_mod h_r_mod h_q_div h_qₑ_div h_rₕ_mod h_rᵢ_mod h_qᵢ_div
                  have h_r_eq : rₑ = r.val := by grind
                  have h_rₕᵢ_eq : rₕ.val = rᵢ.val := by grind
                  have h_qₕᵢ_eq : qₕ.val = qᵢ.val := by grind
                  simp [h_q'_div, h_r_eq, h_rₕᵢ_eq, h_qₕᵢ_eq]
                  symm
                  rw [split_apply]
                  apply congrArg X.data
                  apply Fin.ext
                  let u : ℕ := (rᵢ.val * ((s.tail.take (d + 1)).drop (1 % ((d + 1) ⊓ (s.length - 1)))).prod + qᵢ.val) * (s.drop (d + 1 + 1)).prod + r.val
                  change k * (s.drop 1).prod + u = k * s.tail.prod + u
                  exact congrArg (fun n => k * n + u)
                    (congrArg List.prod (Tail.eq.Drop_1 s).symm)
                  all_goals try simp [List.prod_append, Rotate.eq.AppendDrop__Take]


-- created on 2025-11-02
-- updated on 2026-12-16
