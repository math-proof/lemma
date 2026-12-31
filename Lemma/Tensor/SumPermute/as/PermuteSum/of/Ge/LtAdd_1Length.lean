import Lemma.Nat.ModAddMul.eq.Mod
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.DropPermute__Neg.eq.AppendDropTake.of.Ge.GtLength
import Lemma.List.EraseIdxPermute__Neg.eq.EraseIdx.of.Ge
import Lemma.List.GetPermute__Neg.eq.Get.of.Ge
import Lemma.List.MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength
import Lemma.List.ProdRotate.eq.MulProdS
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.TakePermute__Neg.eq.Take
import Lemma.Nat.Add.ge.Sub
import Lemma.Nat.DivDiv
import Lemma.Nat.Lt_Sub_Sub.of.Ge.Gt
import Lemma.Nat.Sub_Sub.eq.Add.of.Ge
import Lemma.Nat.ToNatSub_Neg.eq.Add_1
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.Sum.eq.Sum_Select
open Int Nat Tensor List Bool Vector Fin Set
set_option maxHeartbeats 250000


private lemma congr_idx
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {i : Fin s.length}
  (h_d : ↑i ≥ d)
  (h_toNat : (1 - -(d : ℤ)).toNat = d + 1)
  (t q k r q' r' qₐ rₐ qₑ rₑ qₕ rₕ : ℕ)
  (h_t : t < s[↑i])
  (h_r : r < ((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod)
  (h_q_div : q = k / (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod))
  (h_r_mod : r = k % (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod))
  (h_q'_div : q' = k / (s.drop (↑i + 1)).prod)
  (h_r'_mod : r' = k % (s.drop (↑i + 1)).prod)
  (h_qₐ_div : qₐ = ((q * s[↑i] + t) * (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod) + r) / (s.drop (↑i + 1)).prod)
  (h_rₐ_mod : rₐ = ((q * s[↑i] + t) * (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod) + r) % (s.drop (↑i + 1)).prod)
  (h_qₑ_div : qₑ = qₐ / (((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ (s.take (↑i + 1)).length - 1)).prod)
  (h_rₑ_mod : rₑ = qₐ % (((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ (s.take (↑i + 1)).length - 1)).prod)
  (h_qₕ_div : qₕ = rₑ / (((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).take (((1 - -(d : ℤ)).toNat ⊓ (s.take (↑i + 1)).length - 1) % ((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).length)).prod)
  (h_rₕ_mod : rₕ = rₑ % (((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).take (((1 - -(d : ℤ)).toNat ⊓ (s.take (↑i + 1)).length - 1) % ((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).length)).prod) :
  (qₑ * ((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).prod +
      (rₕ * (((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).drop
          (((1 - -(d : ℤ)).toNat ⊓ (s.take (↑i + 1)).length - 1) %
            ((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).length)).prod +
        qₕ)) * (s.drop (↑i + 1)).prod + rₐ =
    (q' * s[↑i] + t) * (s.drop (↑i + 1)).prod + r' := by
  simp only [h_toNat] at *
  simp at ⊢ h_qₕ_div h_rₕ_mod h_qₑ_div h_rₑ_mod
  rw [EqMin.of.Le h_d] at ⊢ h_qₕ_div h_rₕ_mod h_qₑ_div h_rₑ_mod
  simp [DropTake.eq.TakeDrop] at ⊢ h_qₕ_div h_rₕ_mod h_qₑ_div h_rₑ_mod
  rw [Sub_Sub.eq.Add.of.Ge.comm (by omega)] at *
  rw [EqMod.of.Lt (show d < (d + 1) by omega)] at *
  rw [TakeTake.eq.Take.of.Ge (by omega)] at h_qₕ_div h_rₕ_mod
  simp [TakeDrop.eq.DropTake] at h_qₕ_div h_rₕ_mod
  rw [EqAddSub.of.Ge h_d] at *
  rw [@Nat.EqSubAdd.left]
  rw [ProdTake_1.eq.Get_0.GtLength_0 (by simp)]
  simp
  simp [Mul_Mul.eq.MulMul] at h_rₐ_mod
  simp [ProdRotate.eq.Prod] at *
  rw [ProdTake_Add_1.eq.Mul_ProdTake.GtLength (by simp; omega)] at ⊢ h_qₑ_div h_rₑ_mod
  simp at ⊢ h_qₑ_div h_rₑ_mod
  simp [TakeDrop.eq.DropTake] at ⊢ h_qₑ_div h_rₑ_mod
  simp [EqAddSub.of.Ge h_d] at ⊢ h_qₑ_div h_rₑ_mod
  simp [h_rₑ_mod] at h_qₕ_div h_rₕ_mod
  rw [Mul_Mul.eq.MulMul] at h_qₐ_div
  rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₐ_div
  simp [h_qₐ_div] at h_qₕ_div h_rₕ_mod
  rw [MulAdd.eq.AddMulS, MulMul.eq.Mul_Mul, AddAdd.eq.Add_Add] at h_qₕ_div
  erw [ModAddMul.eq.Mod] at h_qₕ_div
  erw [EqMod.of.Lt (AddMul.lt.Mul.of.Lt.Lt h_t (LtDiv.of.Lt_Mul h_r))] at h_qₕ_div
  rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₕ_div
  rw [h_qₕ_div]
  repeat rw [MulAdd.eq.AddMulS]
  repeat rw [Add_Add.eq.AddAdd, AddAdd.comm]
  conv_rhs => rw [AddAdd.comm]
  simp [h_r'_mod, h_r_mod, h_rₐ_mod]
  rw [DivDiv.comm]
  simp [DivDiv.eq.Div_Mul]
  rw [mul_comm (a := s[i.val])]
  rw [Mul_Mul.eq.MulMul]
  rw [MulMul.eq.Mul_Mul]
  conv_lhs =>
    arg 1
    arg 1
    arg 2
    rw [MulMul.eq.Mul_Mul]
  conv_rhs => rw [MulMul.eq.Mul_Mul]
  erw [AddMulS.eq.MulAdd]
  have h_div0 :
    k % (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod) /
      ((s.drop (↑i + 1)).prod * ((s.take ↑i).drop (↑i - d)).prod) = 0 := by
    apply Div.eq.Zero.of.Lt
    rw [_root_.mul_comm]
    exact Nat.mod_lt _ (Lt0Mul.of.Gt_0.Gt_0 (by grind) (by grind))
  simp [h_div0]
  left
  rw [MulAdd.eq.AddMulS, MulMul.eq.Mul_Mul, AddAdd.eq.Add_Add] at h_qₐ_div
  simp [h_rₕ_mod, h_qₑ_div, h_r_mod, h_qₐ_div]
  erw [DivAddMul.eq.Add_Div.of.Gt_0]
  ·
    rw [Div_Mul.eq.DivDiv.comm]
    rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
    simp [DivDiv.eq.Div_Mul.comm, h_q_div]
    erw [Div.eq.Zero.of.Lt h_t]
    simp
    rw [Div_Mul.eq.DivDiv.comm]
    rw [ModDivMod_Mul.eq.ModDiv]
    simp [← h_q'_div]
    apply EqAddMulDiv
  ·
    apply Lt0Mul.of.Gt_0.Gt_0
    repeat grind

private lemma lt_get_tail
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {i : Fin s.length}
  {t q k r q' r' : ℕ}
  {j : Fin s.prod}
-- given
  (X : Tensor α s)
  (h_d : ↑i ≥ d)
  (h_toNat : (1 - -(d : ℤ)).toNat = d + 1)
  (h_t : t < s[i])
  (h_r : r < ((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod)
  (h_q_div : q = k / (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod))
  (h_r_mod : r = k % (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod))
  (h_q'_div : q' = k / (s.drop (↑i + 1)).prod)
  (h_r'_mod : r' = k % (s.drop (↑i + 1)).prod)
  (h_lt : (q * s[i] + t) * (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod) + r < ((s.take (↑i + 1)).take ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat) ++ ((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ (s.take (↑i + 1)).length - 1)).prod * (s.drop (↑i + 1)).prod)
  (h_j : (j : ℕ) = (q' * s[i] + t) * (s.drop (↑i + 1)).prod + r') :
-- imply
  ((⟨X.data.splitAt (↑i + 1)⟩ :
      Tensor (List.Vector α (s.drop (↑i + 1)).prod) (s.take (↑i + 1))).permuteTail
        (1 - -(d : ℤ)).toNat).data.flatten.get
      ⟨(q * s[i] + t) * (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod) + r, h_lt⟩ =
    X.data.get j := by
-- proof
  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
  have h_qₐ := qₐ.isLt
  erw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₐrₐ]
  unfold permuteTail Tensor.rotate
  simp
  rw [GetCast.eq.Get.of.Eq.fin]
  ·
    simp only [ProdAppend.eq.MulProdS] at h_qₐ
    let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_qₐ
    let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
    have h_rₑ := rₑ.isLt
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₑrₑ]
    simp
    rw [GetCast.eq.Get.of.Eq.fin]
    ·
      simp only [ProdRotate.eq.MulProdS] at h_rₑ
      let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_rₑ
      let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
      rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₕrₕ]
      rw [GetTranspose.eq.Get.fin]
      repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
      apply congrArg
      apply Fin.eq_of_val_eq
      rw [h_j]
      exact congr_idx h_d h_toNat t q k r q' r' qₐ rₐ qₑ rₑ qₕ rₕ
        h_t h_r h_q_div h_r_mod h_q'_div h_r'_mod
        h_qₐ_div h_rₐ_mod h_qₑ_div h_rₑ_mod h_qₕ_div h_rₕ_mod
    ·
      rw [MulProdS.eq.ProdAppend]
      rw [Rotate.eq.AppendDrop__Take]
  ·
    rw [MulProdS.eq.ProdAppend]

private lemma ndarray_lt_get_tail
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {i : Fin s.length}
  {t q k r q' r' : ℕ}
  {j : Fin s.prod}
-- given
  (X : NDArray α s)
  (h_d : ↑i ≥ d)
  (h_toNat : (1 - -(d : ℤ)).toNat = d + 1)
  (h_t : t < s[i])
  (h_r : r < ((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod)
  (h_q_div : q = k / (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod))
  (h_r_mod : r = k % (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod))
  (h_q'_div : q' = k / (s.drop (↑i + 1)).prod)
  (h_r'_mod : r' = k % (s.drop (↑i + 1)).prod)
  (h_lt : (q * s[i] + t) * (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod) + r < ((s.take (↑i + 1)).take ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat) ++ ((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ (s.take (↑i + 1)).length - 1)).prod * (s.drop (↑i + 1)).prod)
  (h_j : (j : ℕ) = (q' * s[i] + t) * (s.drop (↑i + 1)).prod + r') :
-- imply
  Function.flatten
    ((⟨Function.splitAt X.data (↑i + 1)⟩ :
      NDArray (Fin (s.drop (↑i + 1)).prod → α) (s.take (↑i + 1))).permuteTail
        (1 - -(d : ℤ)).toNat).data
    ⟨(q * s[i] + t) * (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod) + r, h_lt⟩ =
    X.data j := by
-- proof
  have split_apply : ∀ {γ : Type _} {S : List ℕ} {dd : ℕ} (v : Fin S.prod → γ)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    Function.splitAt v dd ii jj =
      v ⟨ii.val * (S.drop dd).prod + jj.val, by rw [← S.prod_take_mul_prod_drop dd]; exact AddMul.lt.Mul ii jj⟩ := by
    intro γ S dd v ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  have flatten_at : ∀ {γ : Type _} {m n : ℕ} (v : Fin m → Fin n → γ) (idx : Fin (m * n))
    (qq : Fin m) (rr : Fin n) (hh : idx.val = qq.val * n + rr.val),
    Function.flatten v idx = v qq rr := by
    intro γ m n v idx qq rr hh
    have h_idx : idx = finProdFinEquiv (qq, rr) := by
      apply Fin.ext
      simp [hh, Nat.mul_comm, Nat.add_comm]
    simp [h_idx, Function.flatten, Equiv.symm_apply_apply]
  have hcastEval : ∀ {γ : Type _} {m p : ℕ} (h : m = p) (v : Fin m → γ) (jj : Fin p),
      cast (congrArg (fun n => Fin n → γ) h) v jj = (v ∘ Fin.cast h.symm) jj := by
    intro γ m p h v jj
    subst h
    rfl
  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
  have h_qₐ := qₐ.isLt
  have h_rₐ := rₐ.isLt
  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
  rw [flatten_at (qq := qₐ) (rr := rₐ) (hh := by simpa using h_qₐrₐ)]
  unfold NDArray.permuteTail
  dsimp only
  erw [hcastEval]
  case h => simp [List.prod_append]
  simp only [Function.comp_apply]
  unfold NDArray.rotate
  dsimp only
  unfold Function.map
  dsimp only
  simp only [ProdAppend.eq.MulProdS] at h_qₐ
  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_qₐ
  let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
  have h_rₑ := rₑ.isLt
  rw [flatten_at (qq := qₑ) (rr := rₑ) (hh := by simp only [Fin.val_cast]; simpa using h_qₑrₑ)]
  erw [hcastEval]
  case h => rw [Rotate.eq.AppendDrop__Take]
  simp only [Function.comp_apply]
  erw [hcastEval]
  case h => rw [List.prod_append]
  simp only [Function.comp_apply]
  simp only [ProdRotate.eq.MulProdS] at h_rₑ
  let ⟨qₕ, rₕ, h_qₕrₕ⟩ := Any_Eq_AddMul.Lt_Mul h_rₑ
  let ⟨h_qₕ_div, h_rₕ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₕrₕ
  rw [flatten_at (qq := qₕ) (rr := rₕ) (hh := by simp only [Fin.val_cast]; simpa using h_qₕrₕ)]
  unfold Function.transpose
  repeat rw [split_apply]
  apply congrArg X.data
  apply Fin.ext
  rw [h_j]
  exact congr_idx h_d h_toNat t q k r q' r' qₐ rₐ qₑ rₑ qₕ rₕ
    h_t h_r h_q_div h_r_mod h_q'_div h_r'_mod
    h_qₐ_div h_rₐ_mod h_qₑ_div h_rₑ_mod h_qₕ_div h_rₕ_mod

@[path]
private lemma main
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {i : Fin s.length}
-- given
  (h_i : i.val + 1 < s.length)
  (h_d : i ≥ d)
  (X : Tensor α s) :
-- imply
  (X.permute i (-d)).sum (i - d) ≃ X.sum i := by
-- proof
  simp [@Tensor.Permute.eq.Ite]
  have h_toNat := ToNatSub_Neg.eq.Add_1 d
  have h_sub_lt : (s.permute i (-d)).length > i - d := by
    simp
    apply LtSub.of.Lt i.isLt
  have := NeZero.pos d
  split_ifs
  repeat omega
  rw [Sum.eq.Sum_Select]
  rw [Sum.eq.Sum_Select.of.GtLength]
  have h_eraseIdx := EraseIdxPermute__Neg.eq.EraseIdx.of.Ge h_d
  have h_get := GetPermute__Neg.eq.Get.of.Ge (d := d) h_d
  apply SEqSumS.of.All_SEq.Eq.Eq h_eraseIdx h_get
  ·
    intro t
    have h_t := t.isLt
    apply SEq.of.SEqDataS.Eq h_eraseIdx
    simp
    rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
    conv_rhs => rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
    simp
    simp [h_get] at h_t
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp
      rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
      simpa [h_get]
    ·
      simp
      rw [LengthSlice_Mul.eq.ProdTake.of.GtGet.GtLength (by omega) (by omega)]
      rw [ProdEraseIdx.eq.MulProdS]
    ·
      simp at h_get
      apply SEq.of.All_EqGetS.Eq.fin
      ·
        have h_ne_0 := Ne_0.of.Gt h_t
        intro k
        have h_k := k.isLt
        obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_k
        have h_r := r.isLt
        obtain ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
        have h_drop_permute := DropPermute__Neg.eq.AppendDropTake.of.Ge.GtLength i.isLt h_d
        simp [h_drop_permute] at h_r h_q_div h_r_mod
        have h_q := q.isLt
        simp at h_k
        rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength h_sub_lt (by simpa [h_get])] at h_k
        rw [EraseIdxPermute__Neg.eq.EraseIdx.of.Ge h_d] at h_k
        have h_lt : k < (⟨t, (X.data.splitAt (i + 1)).length, s[i]⟩ : Slice).length (s.take (i + 1)).prod * (s.drop (i + 1)).prod := by
          simp
          rwa [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength (by simp) (by omega)]
        obtain ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
        obtain ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
        have h_q' := q'.isLt
        simp [List.Vector.length] at h_q
        rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength h_sub_lt (by simpa [h_get])] at h_q
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
        rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
        rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by omega) (by simp)]
        simp [List.Vector.length]
        have h_i1_le := LeAdd_1 i
        have h_LeAddS := LeAddS.of.Le 1 h_d
        rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by linarith) h_t]
        repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          simp [h_drop_permute, h_get]
          have h_lt : (↑q * s[i.val] + ↑t) * (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod) + ↑r < ((s.take (↑i + 1)).take ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat) ++ ((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ (s.take (↑i + 1)).length - 1)).prod * (s.drop (↑i + 1)).prod := by
            simp only [h_toNat]
            simp
            rw [EqMin.of.Le h_d]
            rw [ProdRotate.eq.Prod]
            rw [MulMul.eq.Mul_Mul]
            conv_rhs => simp [DropTake.eq.TakeDrop]
            rw [Sub_Sub.eq.Add.of.Ge.comm]
            have := Lt_Sub_Sub.of.Ge.Gt i.isLt h_d
            rw [ProdTake_Add_1.eq.Mul_ProdTake.GtLength (show d < (s.drop (i - d)).length by simpa)]
            simp [TakeDrop.eq.DropTake]
            simp [EqAddSub.of.Ge h_d]
            repeat conv_rhs => rw [Mul_Mul.eq.MulMul]
            rw [MulMul.eq.Mul_Mul]
            apply AddMul.lt.Mul.of.Lt.Lt
            ·
              apply AddMul.lt.Mul.of.Lt.Lt _ h_t
              ·
                exact h_sub_lt
              ·
                rw [TakePermute__Neg.eq.Take] at h_q
                rwa [TakeTake.eq.Take.of.Ge (Add.ge.Sub i 1 d)]
            ·
              exact h_r
            ·
              exact h_d
          exact lt_get_tail X h_d h_toNat
            h_t h_r h_q_div h_r_mod h_q'_div h_r'_mod h_lt rfl
        ·
          rw [h_toNat]
          rw [MulProdS.eq.ProdAppend]
          apply congrArg
          simp
          rw [EqMin.of.Le h_d]
          rw [Permute__Neg.eq.Append_AppendRotateDropTake]
          rw [EqMin.of.Le (by omega)]
          rw [Append_Append.eq.AppendAppend]
      ·
        simp
        rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
        ·
          rw [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength _ h_t]
          rw [h_eraseIdx]
        ·
          simpa [h_get]

private lemma ndarray_len_eq
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {i : Fin s.length}
  {t : ℕ}
-- given
  (h_sub_lt : (s.permute i (-d)).length > ↑i - d)
  (h_eraseIdx : (s.permute i (-d)).eraseIdx (↑i - d) = s.eraseIdx ↑i)
  (h_get : (s.permute i (-d))[↑i - d] = s[i])
  (h_t : t < s[i]) :
-- imply
  (⟨t, ((s.permute i (-d)).take (↑i - d + 1)).prod, (s.permute i (-d))[↑i - d]⟩ : Slice).length
    ((s.permute i (-d)).take (↑i - d + 1)).prod * ((s.permute i (-d)).drop (↑i - d + 1)).prod =
    (⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice).length
      (s.take (↑i + 1)).prod * (s.drop (↑i + 1)).prod := by
-- proof
  let PS := s.permute i (-d)
  let D := ↑i - d
  have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength
    (s := PS) (d := D) (i := t) h_sub_lt (by simpa [PS, D, h_get] using h_t)
  simp
  rw [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength (by simp) (by omega)]
  rw [h_length_slice]
  rw [h_eraseIdx]

private lemma ndarray_data_eq
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {i : Fin s.length}
  {t : ℕ}
-- given
  (X : NDArray α s)
  (h_i : i.val + 1 < s.length)
  (h_d : ↑i ≥ d)
  (h_sub_lt : (s.permute i (-d)).length > ↑i - d)
  (h_eraseIdx : (s.permute i (-d)).eraseIdx (↑i - d) = s.eraseIdx ↑i)
  (h_get : (s.permute i (-d))[↑i - d] = s[i])
  (h_t : t < s[i]) :
-- imply
  SEq (Vector := fun n => Fin n → α)
    (Function.flatten
      (Function.getSliceFin
        (Function.splitAt (X.permute i (-d)).data (↑i - d + 1))
        (⟨t, ((s.permute i (-d)).take (↑i - d + 1)).prod, (s.permute i (-d))[↑i - d]⟩ : Slice)))
    (Function.flatten
      (Function.getSliceFin
        (Function.splitAt X.data (↑i + 1))
        (⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice))) := by
-- proof
  have h_toNat := ToNatSub_Neg.eq.Add_1 d
  have h_nFin := ndarray_len_eq h_sub_lt h_eraseIdx h_get h_t
  simp at h_get
  apply SEq.of.All_EqGetS.Eq.fun h_nFin
  ·
    have h_ne_0 := Ne_0.of.Gt h_t
    intro k
    have h_k := k.isLt
    obtain ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_k
    have h_r := r.isLt
    obtain ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
    have h_drop_permute := DropPermute__Neg.eq.AppendDropTake.of.Ge.GtLength i.isLt h_d
    simp [h_drop_permute] at h_r h_q_div h_r_mod
    have h_q := q.isLt
    simp at h_k
    rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength h_sub_lt (by simpa [h_get])] at h_k
    rw [EraseIdxPermute__Neg.eq.EraseIdx.of.Ge h_d] at h_k
    have h_lt : k < (⟨t, (s.take (i + 1)).prod, s[i]⟩ : Slice).length (s.take (i + 1)).prod * (s.drop (i + 1)).prod := by
      simp
      rwa [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength (by simp) (by omega)]
    obtain ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
    obtain ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
    have h_q' := q'.isLt
    have h_q'_nat : ↑q' < (s.take ↑i).prod :=
      LengthSlice.eq.ProdTake.of.GtGet.GtLength.simp
        (s := s) (d := ↑i) (i := t) i.isLt h_t ▸ q'.isLt
    simp at h_q
    rw [LengthSlice.eq.ProdTake.of.GtGet.GtLength h_sub_lt (by simpa [h_get])] at h_q
    let VL := Function.getSliceFin (Function.splitAt (X.permute i (-d)).data (↑i - d + 1))
      (⟨t, ((s.permute i (-d)).take (↑i - d + 1)).prod, (s.permute i (-d))[↑i - d]⟩ : Slice)
    have hflatL : (Function.flatten VL)[k] = VL q r :=
      GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q) (j := r) h_qr VL
    rw [hflatL]
    let k' := k.cast h_nFin
    let VR := Function.getSliceFin (Function.splitAt X.data (↑i + 1))
      (⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice)
    have h_q'r'' : (k' : ℕ) = (q' : ℕ) * (s.drop (↑i + 1)).prod + (r' : ℕ) := by
      simpa [k', Fin.val_cast] using h_q'r'
    have hflatR : (Function.flatten VR)[k'] = VR q' r' :=
      GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q') (j := r') h_q'r'' VR
    erw [hflatR]
    have split_apply : ∀ {γ : Type _} {S : List ℕ} {dd : ℕ} (v : Fin S.prod → γ)
      (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
      Function.splitAt v dd ii jj =
        v ⟨ii.val * (S.drop dd).prod + jj.val, by rw [← S.prod_take_mul_prod_drop dd]; exact AddMul.lt.Mul ii jj⟩ := by
      intro γ S dd v ii jj
      exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
    let PS := s.permute i (-d)
    let D := ↑i - d
    have h_D : D < PS.length := h_sub_lt
    have h_tPS : t < PS[D] := by simpa [PS, D, h_get] using h_t
    have h_sliceL := GetGetSlice.eq.Get.of.GtGet.GtLength.fun
      (s := PS) (d := D) (j := t) h_D h_tPS
      (v := Function.splitAt (X.permute i (-d)).data (D + 1)) (i := q)
    simp only [GetElem.getElem] at h_sliceL
    dsimp only [VL]
    erw [h_sliceL]
    have h_sliceR := GetGetSlice.eq.Get.of.GtGet.GtLength.fun
      (s := s) (d := ↑i) (j := t) i.isLt h_t
      (v := Function.splitAt X.data (↑i + 1)) (i := q')
    simp only [GetElem.getElem] at h_sliceR
    dsimp only [VR]
    erw [h_sliceR]
    rw [split_apply]
    rw [split_apply]
    have h_d_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have h_i_nonlast := h_i
    rw [Tensor.Permute.eq.Ite.ndarray X i (-(d : ℤ))]
    split_ifs <;> try omega
    have hcastEval : ∀ {γ : Type _} {m p : ℕ} (h : m = p) (v : Fin m → γ) (jj : Fin p),
        cast (congrArg (fun n => Fin n → γ) h) v jj = (v ∘ Fin.cast h.symm) jj := by
      intro γ m p h v jj
      subst h
      rfl
    have h_lt' : (↑q * s[i] + ↑t) * (((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod) + ↑r < ((s.take (↑i + 1)).take ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat) ++ ((s.take (↑i + 1)).drop ((s.take (↑i + 1)).length - (1 - -(d : ℤ)).toNat)).rotate ((1 - -(d : ℤ)).toNat ⊓ (s.take (↑i + 1)).length - 1)).prod * (s.drop (↑i + 1)).prod := by
      simp only [h_toNat]
      simp
      rw [EqMin.of.Le h_d]
      rw [ProdRotate.eq.Prod]
      rw [MulMul.eq.Mul_Mul]
      conv_rhs => simp [DropTake.eq.TakeDrop]
      rw [Sub_Sub.eq.Add.of.Ge.comm]
      have := Lt_Sub_Sub.of.Ge.Gt i.isLt h_d
      rw [ProdTake_Add_1.eq.Mul_ProdTake.GtLength (show d < (s.drop (i - d)).length by simpa)]
      simp [TakeDrop.eq.DropTake]
      simp [EqAddSub.of.Ge h_d]
      repeat conv_rhs => rw [Mul_Mul.eq.MulMul]
      rw [MulMul.eq.Mul_Mul]
      apply AddMul.lt.Mul.of.Lt.Lt
      ·
        rw [TakePermute__Neg.eq.Take] at h_q
        have h_take : (s.take (↑i + 1)).take (↑i - d) = s.take (↑i - d) :=
          TakeTake.eq.Take.of.Ge (Add.ge.Sub i 1 d)
        rw [h_take]
        exact AddMul.lt.Mul.of.Lt.Lt h_q h_t
      ·
        exact h_r
      ·
        exact h_d
    dsimp only
    erw [hcastEval]
    simp only [Function.comp_apply]
    let NR : ℕ := (↑q' * s[i] + t) * (s.drop (↑i + 1)).prod + ↑r'
    have h_take_succ : (s.take (↑i + 1)).prod = (s.take ↑i).prod * s[i] := by
      rw [List.take_add_one]
      simp
    have h_prefix : ↑q' * s[i] + t < (s.take (↑i + 1)).prod := by
      have h_mul := AddMul.lt.Mul.of.Lt.Lt h_q'_nat h_t
      simpa [h_take_succ] using h_mul
    have h_j_lt : NR < s.prod := by
      rw [← s.prod_take_mul_prod_drop (↑i + 1)]
      exact AddMul.lt.Mul.of.Lt.Lt h_prefix r'.isLt
    let j : Fin s.prod := ⟨NR, h_j_lt⟩
    have h_j : (j : ℕ) = NR := rfl
    have h_main := ndarray_lt_get_tail (j := j) X h_d h_toNat
      h_t h_r h_q_div h_r_mod h_q'_div h_r'_mod h_lt' h_j
    convert h_main using 2
    ·
      apply Fin.ext
      simp only [Fin.val_cast]
      have h_get' : PS.get ⟨D, h_D⟩ = s[i] := h_get
      have h_mul_get : (↑q : ℕ) * PS.get ⟨D, h_D⟩ = (↑q : ℕ) * s[i] :=
        congrArg (fun x => (↑q : ℕ) * x) h_get'
      have h_drop_prod : ((s.permute i (-↑d)).drop (D + 1)).prod =
          ((s.take ↑i).drop (↑i - d)).prod * (s.drop (↑i + 1)).prod := by
        rw [h_drop_permute, List.prod_append]
      rw [h_mul_get]
      congr 1
      exact congrArg (fun P : ℕ => (↑q * s[i] + t) * P) h_drop_prod
    ·
      rw [h_toNat]
      rw [MulProdS.eq.ProdAppend]
      apply congrArg
      simp
      rw [EqMin.of.Le h_d]
      rw [Permute__Neg.eq.Append_AppendRotateDropTake]
      rw [EqMin.of.Le (by omega)]
      rw [Append_Append.eq.AppendAppend]

@[path]
private lemma ndarray
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {i : Fin s.length}
-- given
  (h_i : i.val + 1 < s.length)
  (h_d : i ≥ d)
  (X : NDArray α s) :
-- imply
  (X.permute i (-d)).sum (i - d) ≃ X.sum i := by
-- proof
  have h_sub_lt : (s.permute i (-d)).length > i - d := by
    simp
    apply LtSub.of.Lt (Nat.lt_of_succ_lt h_i)
  rw [Sum.eq.Sum_Select.ndarray]
  rw [Sum.eq.Sum_Select.of.GtLength.ndarray h_sub_lt]
  have h_eraseIdx : (s.permute i (-d)).eraseIdx (↑i - d) = s.eraseIdx ↑i :=
    EraseIdxPermute__Neg.eq.EraseIdx.of.Ge h_d
  have h_get : (s.permute i (-d))[↑i - d] = s[i] :=
    GetPermute__Neg.eq.Get.of.Ge (d := d) h_d
  let A (t : Fin (s.permute i (-d))[↑i - d]) : NDArray α ((s.permute i (-d)).eraseIdx (↑i - d)) :=
    (X.permute i (-d)).select ⟨↑i - d, h_sub_lt⟩ t
  let B (t : Fin s[i]) : NDArray α (s.eraseIdx ↑i) := X.select i t
  apply SEqSumS.of.All_SEq.Eq.Eq.ndarray (X := A) (Y := B) h_eraseIdx h_get
  ·
    intro t
    have h_t := t.isLt
    apply SEq.of.SEqDataS.Eq.ndarray h_eraseIdx
    simp
    have h_sel_l := Tensor.DataSelect.as.FlattenGetSliceSplitAtData.ndarray
      (X := (X.permute i (-d))) (d := ⟨↑i - d, by omega⟩) (i := ⟨↑t, t.isLt⟩)
    have h_sel_r := Tensor.DataSelect.as.FlattenGetSliceSplitAtData.ndarray
      (X := X) (d := i) (i := ⟨↑t, by simpa [h_get] using t.isLt⟩)
    simp only [A, B, GetElem.getElem]
    simp only [GetElem.getElem] at h_sel_l h_sel_r
    erw [SEq.cast.comm (V := fun n => Fin n → α) h_sel_l]
    erw [SEq.cast.comm (V := fun n => Fin n → α) h_sel_r]
    simp
    simp [h_get] at h_t
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp
      rw [MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength]
      simpa [h_get]
    ·
      simp
      rw [LengthSlice_Mul.eq.ProdTake.of.GtGet.GtLength (by omega) (by omega)]
      rw [ProdEraseIdx.eq.MulProdS]
    · exact ndarray_data_eq X h_i h_d h_sub_lt h_eraseIdx h_get h_t


-- created on 2025-11-16
-- updated on 2026-12-27
