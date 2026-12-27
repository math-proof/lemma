import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Lemma.List.Append_TakeDrop.eq.Take.of.Ge
import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx.of.LeLength
import Lemma.List.TailRotate.eq.Take.of.EqLength_Add_1
import Lemma.List.EraseIdxRotate.eq.AppendEraseIdxDrop.of.GtLength_Add
import Lemma.List.GetRotate.eq.Ite.of.GeLength.GtLength
import Lemma.List.MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength
import Lemma.List.Prod.eq.MulProdEraseIdx.of.GtLength
import Lemma.List.ProdDrop.eq.Get.of.EqLength_Add_1
import Lemma.List.ProdDrop.eq.MulProdS
import Lemma.List.ProdRotate.eq.MulProdS
import Lemma.List.ProdRotate.eq.Prod
import Lemma.List.TakeAppend.eq.Take.of.GeLength
import Lemma.List.TakeTake.eq.Take
import Lemma.Nat.EqMod_1'0
import Lemma.Nat.ToNatSub_Neg.eq.Add_1
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.Sum.eq.Sum_Select
import Lemma.Tensor.SumCast.as.Sum.of.Eq
import Lemma.Vector.GetTranspose.eq.Get
open Nat Vector List Bool Int Tensor Fin Set
set_option maxHeartbeats 250000


private lemma get_tail
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {i : Fin s.length}
  (h : ↑i + 1 = s.length)
  (h_d : ↑i ≥ d)
  (h_i : ↑i = s.length - 1)
  (X : Tensor α s)
  (t k q r q' r' : ℕ)
  (h_t : t < s[↑i])
  (_ : q < (s.take (↑i - d)).prod)
  (h_r : r < ((s.drop (↑i - d)).take d).prod)
  (h_q_div : q = k / ((s.drop (↑i - d)).take d).prod)
  (h_r_mod : r = k % ((s.drop (↑i - d)).take d).prod)
  (h_q'_div : q' = k / (s.drop (↑i + 1)).prod)
  (h_r'_mod : r' = k % (s.drop (↑i + 1)).prod)
  (h_sub_min_eq : (d + 1) ⊓ s.length - 1 = d)
  (h_sub_eq : s.length - (d + 1) = ↑i - d)
  (h_k : k < (s.eraseIdx ↑i).prod)
  (h_lt :
    (q * s[i] + t) * ((s.drop (↑i - d)).take d).prod + r <
      (s.take (s.length - (d + 1))).prod * ((s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).prod) :
  ((X.data.splitAt (s.length - (d + 1))).map fun data =>
      cast (by rw [ProdRotate.eq.MulProdS])
        (data.splitAt (((d + 1) ⊓ s.length - 1) % (s.drop (s.length - (d + 1))).length)).transpose.flatten).flatten.get
    ⟨(q * s[↑i] + t) * ((s.drop (↑i - d)).take d).prod + r, h_lt⟩ =
    X.data.get ⟨(q' * s[↑i] + t) * (s.drop (↑i + 1)).prod + r', by
      have hnil : s.drop (↑i + 1) = [] := Drop.eq.Nil.of.LeLength (show ↑i + 1 ≥ s.length by simp [h_i]; omega)
      simp [hnil] at h_q'_div h_r'_mod ⊢
      rw [EqMod_1'0] at h_r'_mod
      simp [h_q'_div, h_r'_mod]
      rw [Prod.eq.MulProdEraseIdx.of.GtLength (i := ↑i) (by simp)]
      exact AddMul.lt.Mul.of.Lt.Lt h_k h_t⟩ := by
  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
  have h_rₐ := rₐ.isLt
  simp only [ProdRotate.eq.MulProdS] at h_rₐ
  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
  simp
  rw [GetCast.eq.Get.of.Eq.fin]
  ·
    let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_rₐ
    let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₑrₑ]
    rw [GetTranspose.eq.Get.fin]
    repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    apply congrArg
    simp [Drop.eq.Nil.of.LeLength (show i + 1 ≥ s.length by simp [h_i]; omega)] at ⊢ h_q'_div h_r'_mod
    rw [EqMod_1'0] at h_r'_mod
    simp [h_q'_div, h_r'_mod]
    simp [h_sub_eq] at ⊢ h_qₑ_div h_rₑ_mod h_qₐ_div h_rₐ_mod
    have h_q_div := h_q_div
    simp [h_sub_min_eq] at ⊢ h_qₑ_div h_rₑ_mod h_qₐ_div h_rₐ_mod h_r_mod
    simp only [ProdRotate.eq.Prod] at h_qₐ_div h_rₐ_mod
    simp [show s.length - (i - d) = d + 1 by simp [h_i]; omega] at ⊢ h_qₑ_div h_rₑ_mod
    simp [EqAddSub.of.Ge h_d]
    simp [h_qₑ_div, h_rₑ_mod]
    rw [ProdDrop.eq.MulProdS s (i - d) d] at h_qₐ_div h_rₐ_mod
    rw [EqAddSub.of.Ge h_d] at h_qₐ_div h_rₐ_mod
    rw [Div_Mul.eq.DivDiv] at h_qₐ_div
    rw [ProdDrop.eq.Get.of.EqLength_Add_1 h.symm] at *
    rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₐ_div
    simp [Div.eq.Zero.of.Lt h_r] at h_qₐ_div
    rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₐ_div
    simp [MulAdd.eq.AddMulS, MulMul.comm, AddAdd.eq.Add_Add, MulMul.eq.Mul_Mul, h_r_mod] at h_rₐ_mod
    rw [EqMod.of.Lt] at h_rₐ_mod
    ·
      simp [h_qₐ_div, h_rₐ_mod]
      rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
      simp [Add_Add.eq.AddAdd]
      simp [h_q_div]
      rw [ProdDrop.eq.MulProdS s (i - d) d]
      rw [EqAddSub.of.Ge h_d]
      rw [ProdDrop.eq.Get.of.EqLength_Add_1 h.symm]
      rw [Mul_Mul.eq.MulMul]
      simp [AddMulS.eq.MulAdd]
      left
      erw [Div.eq.Zero.of.Lt h_t]
      apply EqAddMulDiv
    ·
      conv_rhs => rw [_root_.mul_comm]
      apply AddMul.lt.Mul.of.Lt.Lt h_t
      apply LtMod.of.Gt_0
      grind
  ·
    simp [Rotate.eq.AppendDrop__Take]

private lemma ndarray_get_tail
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {i : Fin s.length}
  {t k q r q' r' : ℕ}
-- given
  (X : NDArray α s)
  (h : ↑i + 1 = s.length)
  (h_d : ↑i ≥ d)
  (h_i : ↑i = s.length - 1)
  (h_t : t < s[i])
  (h_r : r < ((s.drop (↑i - d)).take d).prod)
  (h_q_div : q = k / ((s.drop (↑i - d)).take d).prod)
  (h_r_mod : r = k % ((s.drop (↑i - d)).take d).prod)
  (h_q'_div : q' = k / (s.drop (↑i + 1)).prod)
  (h_r'_mod : r' = k % (s.drop (↑i + 1)).prod)
  (h_sub_min_eq : (d + 1) ⊓ s.length - 1 = d)
  (h_sub_eq : s.length - (d + 1) = ↑i - d)
  (h_k : k < (s.eraseIdx ↑i).prod)
  (h_lt :
    (q * s[i] + t) * ((s.drop (↑i - d)).take d).prod + r <
      (s.take (s.length - (d + 1))).prod * ((s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).prod) :
-- imply
  (X.permuteTail (d + 1)).data
    ⟨(q * s[i] + t) * ((s.drop (↑i - d)).take d).prod + r, by rwa [List.prod_append]⟩ =
  X.data ⟨(q' * s[i] + t) * (s.drop (↑i + 1)).prod + r', by have hnil : s.drop (↑i + 1) = [] := Drop.eq.Nil.of.LeLength (show ↑i + 1 ≥ s.length by simp [h_i]; omega); simp [hnil] at h_q'_div h_r'_mod ⊢; rw [EqMod_1'0] at h_r'_mod; simp [h_q'_div, h_r'_mod]; rw [Prod.eq.MulProdEraseIdx.of.GtLength (i := ↑i) (by simp)]; exact AddMul.lt.Mul.of.Lt.Lt h_k h_t⟩ := by
-- proof
  have split_apply : ∀ {S : List ℕ} {dd : ℕ} (v : Fin S.prod → α)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    Function.splitAt v dd ii jj =
      v ⟨ii.val * (S.drop dd).prod + jj.val, by rw [← S.prod_take_mul_prod_drop dd]; exact AddMul.lt.Mul ii jj⟩ := by
    intro S dd v ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  have flatten_at : ∀ {m n : ℕ} (v : Fin m → Fin n → α) (idx : Fin (m * n))
    (qq : Fin m) (rr : Fin n) (hh : idx.val = qq.val * n + rr.val),
    Function.flatten v idx = v qq rr := by
    intro m n v idx qq rr hh
    have h_k : idx = finProdFinEquiv (qq, rr) := by
      apply Fin.ext
      simp [hh, Nat.mul_comm, Nat.add_comm]
    simp [h_k, Function.flatten, Equiv.symm_apply_apply]
  have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (j : Fin p) := by
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v j
  let ⟨qₐ, rₐ, h_qₐrₐ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
  have h_rₐ := rₐ.isLt
  simp only [ProdRotate.eq.MulProdS] at h_rₐ
  let ⟨h_qₐ_div, h_rₐ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₐrₐ
  unfold NDArray.permuteTail
  dsimp only
  erw [hcastEval]
  case h => simp [List.prod_append]
  simp
  rw [flatten_at (qq := qₐ) (rr := rₐ) (hh := by simpa using h_qₐrₐ)]
  unfold NDArray.rotate
  dsimp only
  unfold Function.map
  dsimp only
  erw [hcastEval]
  case h => rw [Rotate.eq.AppendDrop__Take]
  erw [hcastEval]
  case h => rw [List.prod_append]
  let ⟨qₑ, rₑ, h_qₑrₑ⟩ := Any_Eq_AddMul.Lt_Mul h_rₐ
  let ⟨h_qₑ_div, h_rₑ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₑrₑ
  rw [flatten_at (qq := qₑ) (rr := rₑ) (hh := by simp only [Fin.val_cast]; simpa using h_qₑrₑ)]
  simp only [Function.transpose]
  repeat rw [split_apply]
  apply congrArg
  simp [Drop.eq.Nil.of.LeLength (show i + 1 ≥ s.length by simp [h_i]; omega)] at ⊢ h_q'_div h_r'_mod
  rw [EqMod_1'0] at h_r'_mod
  simp [h_q'_div, h_r'_mod]
  simp [h_sub_eq] at ⊢ h_qₑ_div h_rₑ_mod h_qₐ_div h_rₐ_mod
  have h_q_div := h_q_div
  simp [h_sub_min_eq] at ⊢ h_qₑ_div h_rₑ_mod h_qₐ_div h_rₐ_mod h_r_mod
  simp only [ProdRotate.eq.Prod] at h_qₐ_div h_rₐ_mod
  simp [show s.length - (i - d) = d + 1 by simp [h_i]; omega] at ⊢ h_qₑ_div h_rₑ_mod
  simp [EqAddSub.of.Ge h_d]
  simp [h_qₑ_div, h_rₑ_mod]
  rw [ProdDrop.eq.MulProdS s (i - d) d] at h_qₐ_div h_rₐ_mod
  rw [EqAddSub.of.Ge h_d] at h_qₐ_div h_rₐ_mod
  rw [Div_Mul.eq.DivDiv] at h_qₐ_div
  rw [ProdDrop.eq.Get.of.EqLength_Add_1 h.symm] at *
  rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₐ_div
  simp [Div.eq.Zero.of.Lt h_r] at h_qₐ_div
  rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)] at h_qₐ_div
  simp [MulAdd.eq.AddMulS, MulMul.comm, AddAdd.eq.Add_Add, MulMul.eq.Mul_Mul, h_r_mod] at h_rₐ_mod
  rw [EqMod.of.Lt] at h_rₐ_mod
  ·
    simp [h_qₐ_div, h_rₐ_mod]
    rw [DivAddMul.eq.Add_Div.of.Gt_0 (by grind)]
    simp [Add_Add.eq.AddAdd]
    simp [h_q_div]
    rw [ProdDrop.eq.MulProdS s (i - d) d]
    rw [EqAddSub.of.Ge h_d]
    rw [ProdDrop.eq.Get.of.EqLength_Add_1 h.symm]
    rw [Mul_Mul.eq.MulMul]
    simp [AddMulS.eq.MulAdd]
    left
    erw [Div.eq.Zero.of.Lt h_t]
    apply EqAddMulDiv
  ·
    conv_rhs => rw [_root_.mul_comm]
    apply AddMul.lt.Mul.of.Lt.Lt h_t
    apply LtMod.of.Gt_0
    grind

private lemma ndarray_get_tail_left
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {i : Fin s.length}
  {h_D : (↑i - d) <
    (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).length}
  {t : ℕ}
  {k' : Fin ((⟨t,
      ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take
        (↑i - d + 1)).prod,
      (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'h_D⟩ :
      Slice).length
    ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take
      (↑i - d + 1)).prod *
    ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).drop
      (↑i - d + 1)).prod)}
  {q_f : Fin ((⟨t,
      ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take
        (↑i - d + 1)).prod,
      (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'h_D⟩ :
      Slice).length
    ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take
      (↑i - d + 1)).prod)}
  {r_f : Fin ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).drop
    (↑i - d + 1)).prod}
-- given
  (X : NDArray α s)
  (h_tPS : t <
    (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'h_D)
  (h_get :
    (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'h_D =
      s[i])
  (h_dropP :
    (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).drop
        (↑i - d + 1) =
      (s.drop (↑i - d)).take d)
  (h_qr : (k' : ℕ) = q_f.val * ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).drop (↑i - d + 1)).prod + r_f.val)
  (h_bound : (q_f.val * s[i] + t) * ((s.drop (↑i - d)).take d).prod + r_f.val <
    (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).prod) :
-- imply
  (Function.flatten
      (Function.getSliceFin
        (Function.splitAt (X.permuteTail (d + 1)).data (↑i - d + 1))
        (⟨t,
          ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take
            (↑i - d + 1)).prod,
          (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'h_D⟩ :
          Slice)))[k'] =
    (X.permuteTail (d + 1)).data
      ⟨(q_f.val * s[i] + t) * ((s.drop (↑i - d)).take d).prod + r_f.val, h_bound⟩ := by
-- proof
  let PS : List ℕ :=
    s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)
  let D := ↑i - d
  let Ldata := (X.permuteTail (d + 1)).data
  let V := Function.getSliceFin (Function.splitAt Ldata (D + 1))
    (⟨t, ↑(PS.take (D + 1)).prod, ↑(PS[D]'h_D)⟩ : Slice)
  have hflat : (Function.flatten V)[k'] = V q_f r_f := by
    exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q_f) (j := r_f)
      (h_t := h_qr) V
  rw [hflat]
  have h_slice := GetGetSlice.eq.Get.of.GtGet.GtLength.fun
    (s := PS) (d := D) (j := t) h_D h_tPS
    (v := Function.splitAt Ldata (D + 1)) (i := q_f)
  simp only [GetElem.getElem] at h_slice
  dsimp only [V]
  erw [h_slice]
  have split_apply : ∀ {S : List ℕ} {dd : ℕ} (v : Fin S.prod → α)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    Function.splitAt v dd ii jj =
      v ⟨ii.val * (S.drop dd).prod + jj.val, by rw [← S.prod_take_mul_prod_drop dd]; exact AddMul.lt.Mul ii jj⟩ := by
    intro S dd v ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  rw [split_apply]
  dsimp only [Ldata]
  apply congrArg (X.permuteTail (d + 1)).data
  apply Fin.ext
  dsimp only [PS, D] at h_get h_dropP ⊢
  simp only [GetElem.getElem] at h_get
  simp only [h_get, h_dropP, GetElem.getElem]

private lemma ndarray_get_tail_right
  [AddCommMonoid α]
  {s : List ℕ}
  {i : Fin s.length}
  {t n : ℕ}
  {k : Fin n}
  {q_f : Fin ((⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice).length (s.take (↑i + 1)).prod)}
  {r_f : Fin (s.drop (↑i + 1)).prod}
-- given
  (X : NDArray α s)
  (h_n : n = (⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice).length (s.take (↑i + 1)).prod * (s.drop (↑i + 1)).prod)
  (h_qr : (k : ℕ) = q_f.val * (s.drop (↑i + 1)).prod + r_f.val)
  (h_t : t < s[i])
  (h_bound : (q_f.val * s[i] + t) * (s.drop (↑i + 1)).prod + r_f.val < s.prod) :
-- imply
  (Function.flatten
      (Function.getSliceFin (Function.splitAt X.data (↑i + 1))
        (⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice)))[k.cast h_n] =
    X.data ⟨(q_f.val * s[i] + t) * (s.drop (↑i + 1)).prod + r_f.val, h_bound⟩ := by
-- proof
  let k' := k.cast h_n
  have h_qr' : (k' : ℕ) = q_f.val * (s.drop (↑i + 1)).prod + r_f.val := by
    have := h_qr
    rwa [Fin.val_cast]
  let VR := Function.getSliceFin (Function.splitAt X.data (↑i + 1))
    (⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice)
  have hflat : (Function.flatten VR)[k'] = VR q_f r_f := by
    exact GetFlatten.eq.Get.of.Eq_AddMul.fun (i := q_f) (j := r_f)
      (h_t := h_qr') VR
  rw [hflat]
  have h_slice := GetGetSlice.eq.Get.of.GtGet.GtLength.fun
    (s := s) (d := ↑i) (j := t) i.isLt (by exact_mod_cast h_t)
    (v := Function.splitAt X.data (↑i + 1)) (i := q_f)
  simp only [GetElem.getElem] at h_slice
  dsimp only [VR]
  erw [h_slice]
  have split_apply_r : ∀ {S : List ℕ} {dd : ℕ} (v : Fin S.prod → α)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
    Function.splitAt v dd ii jj =
      v ⟨ii.val * (S.drop dd).prod + jj.val, by rw [← S.prod_take_mul_prod_drop dd]; exact AddMul.lt.Mul ii jj⟩ := by
    intro S dd v ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  rw [split_apply_r]
  apply congrArg X.data
  apply Fin.ext
  simp

private lemma ndarray_ltL
  {s : List ℕ} {i : Fin s.length}
  {d q r t : ℕ}
-- given
  (h : ↑i + 1 = s.length) (h_d : ↑i ≥ d)
  (h_q : q < (s.take (↑i - d)).prod)
  (h_r : r < ((s.drop (↑i - d)).take d).prod)
  (h_t : t < s[i]) :
-- imply
  (q * s[i] + t) * ((s.drop (↑i - d)).take d).prod + r < (s.take (s.length - (d + 1))).prod * ((s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).prod := by
-- proof
  have h_sub_eq : s.length - (d + 1) = ↑i - d := by omega
  simp [h_sub_eq]
  simp only [ProdRotate.eq.Prod]
  rw [ProdDrop.eq.MulProdS s (i - d) d]
  rw [EqAddSub.of.Ge h_d]
  rw [Mul_Mul.eq.MulMul, MulMul.comm]
  apply AddMul.lt.Mul.of.Lt.Lt _ h_r
  rw [ProdDrop.eq.Get.of.EqLength_Add_1 h.symm]
  apply AddMul.lt.Mul.of.Lt.Lt h_q (by exact_mod_cast h_t)

private lemma ndarray_boundL
  {s : List ℕ} {i : Fin s.length}
  {d q r t : ℕ}
-- given
  (h_lt : (q * s[i] + t) * ((s.drop (↑i - d)).take d).prod + r <
    (s.take (s.length - (d + 1))).prod * ((s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).prod) :
-- imply
  (q * s[i] + t) * ((s.drop (↑i - d)).take d).prod + r < (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).prod := by
-- proof
  have := h_lt
  rwa [List.prod_append]

private lemma ndarray_boundR
  {s : List ℕ} {i : Fin s.length}
  {q r k t : ℕ}
-- given
  (h : ↑i + 1 = s.length)
  (h_t : t < s[i])
  (h_k : k < (s.eraseIdx ↑i).prod)
  (h_q_div : q = k / (s.drop (↑i + 1)).prod)
  (h_r_mod : r = k % (s.drop (↑i + 1)).prod) :
-- imply
  (q * s[i] + t) * (s.drop (↑i + 1)).prod + r < s.prod := by
-- proof
  have := h
  have hnil : s.drop (↑i + 1) = [] := Drop.eq.Nil.of.LeLength (show ↑i + 1 ≥ s.length by omega)
  have hd := h_q_div
  have hm := h_r_mod
  simp [hnil] at hd hm ⊢
  rw [EqMod_1'0] at hm
  simp [hd, hm]
  rw [Prod.eq.MulProdEraseIdx.of.GtLength (i := ↑i) i.isLt]
  exact AddMul.lt.Mul.of.Lt.Lt h_k h_t

private lemma ndarray_dropP
  {s : List ℕ} {i : Fin s.length} {d : ℕ}
-- given
  (h_d : ↑i ≥ d) (h_i : ↑i + 1 = s.length) :
-- imply
  (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).drop (↑i - d + 1) = (s.drop (↑i - d)).take d := by
-- proof
  have := h_d
  have := h_i
  let D := ↑i - d
  have h_sub_min_eq : (d + 1) ⊓ s.length - 1 = d := by omega
  have h_sub_eq : s.length - (d + 1) = ↑i - d := by omega
  have h_tlen : (s.take (s.length - (d + 1))).length = s.length - (d + 1) := by
    rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
  have h_ge : D + 1 ≥ (s.take (s.length - (d + 1))).length := by
    rw [h_tlen, h_sub_eq]
    exact Nat.le_succ D
  have h_one : D + 1 - (s.length - (d + 1)) = 1 := by
    rw [h_sub_eq]
    exact Nat.add_sub_cancel_left D 1
  have h_lenD : (s.drop D).length = d + 1 := by
    rw [List.length_drop]
    show s.length - (↑i - d) = d + 1
    omega
  rw [DropAppend.eq.Drop.of.LeLength h_ge]
  rw [h_tlen, h_one, h_sub_min_eq]
  rw [show s.drop (s.length - (d + 1)) = s.drop D by rw [h_sub_eq]]
  have h_drop_tail : ∀ l : List ℕ, l.drop 1 = l.tail := by
    intro l
    cases l <;> rfl
  rw [h_drop_tail]
  exact TailRotate.eq.Take.of.EqLength_Add_1 h_lenD

private lemma ndarray_takeQ
  {s : List ℕ} {i : Fin s.length} {d : ℕ}
-- given
  (h_d : ↑i ≥ d) (h : ↑i + 1 = s.length) :
-- imply
  (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take (↑i - d) = s.take (↑i - d) := by
-- proof
  have := h_d
  have := h
  have h_sub_eq : s.length - (d + 1) = ↑i - d := by omega
  have h_tlen : (s.take (s.length - (d + 1))).length = s.length - (d + 1) := by
    rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)]
  have h_le : ↑i - d ≤ (s.take (s.length - (d + 1))).length := by
    rw [h_tlen, h_sub_eq]
  rw [TakeAppend.eq.Take.of.GeLength h_le]
  rw [List.take_take]
  simp [h_sub_eq]

private lemma ndarray_subEq
  {s : List ℕ} {i : Fin s.length} {d : ℕ}
-- given
  (h_d : ↑i ≥ d) (h : ↑i + 1 = s.length) :
-- imply
  s.length - (d + 1) = ↑i - d := by
-- proof
  have := h_d
  have := h
  omega

private lemma ndarray_prodP
  {s : List ℕ} {i : Fin s.length} {d : ℕ}
-- given
  (h_d : ↑i ≥ d) (h : ↑i + 1 = s.length) :
-- imply
  ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).drop (↑i - d + 1)).prod = ((s.drop (↑i - d)).take d).prod :=
-- proof
  congrArg List.prod (ndarray_dropP h_d h)

private lemma ndarray_prodQ
  {s : List ℕ} {i : Fin s.length} {d : ℕ}
-- given
  (h_d : ↑i ≥ d) (h : ↑i + 1 = s.length) :
-- imply
  ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take (↑i - d)).prod = (s.take (↑i - d)).prod :=
-- proof
  congrArg List.prod (ndarray_takeQ h_d h)

private lemma ndarray_len_eq
  {s : List ℕ}
  {i : Fin s.length}
  {t : ℕ}
-- given
  (h : ↑i + 1 = s.length)
  (h_d : ↑i ≥ d)
  (h_i : ↑i = s.length - 1)
  (h_t : t < s[i]) :
-- imply
  (⟨t, ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take (↑i - d + 1)).prod,
      (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'(by simp; omega)⟩ : Slice).length
      ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take (↑i - d + 1)).prod * ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).drop (↑i - d + 1)).prod =
    (⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice).length
      (s.take (↑i + 1)).prod * (s.drop (↑i + 1)).prod := by
-- proof
  have := h
  have := h_d
  have h_eraseIdx : (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).eraseIdx (↑i - d) = s.eraseIdx ↑i := by
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by simp; omega)]
    simp
    rw [EraseIdxRotate.eq.AppendEraseIdxDrop.of.GtLength_Add (by simp; omega)]
    conv_rhs => rw [EraseIdx.eq.Append_Drop_Add_1]
    rw [EqMin.of.Le (by omega)]
    simp [h_i]
    rw [@Nat.SubSub.eq.Sub_Add (b := 1)]
    rw [Add.comm (a := 1)]
    simp
    rw [AddAdd.eq.Add_Add]
    rw [EqAddSub.of.Ge (by omega)]
    simp
    rw [show 1 + d = d + 1 by omega]
    rw [EqAddSub.of.Ge (by omega)]
    simp
    have := Append_TakeDrop.eq.Take.of.Ge (s := s) (i := s.length - 1) (d := d) (by omega)
    rw [@Nat.SubSub.eq.Sub_Add (b := 1)] at this
    rwa [show 1 + d = d + 1 by omega] at this
  have h_get : (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'(by simp; omega) = s[i] := by
    rw [GetAppend.eq.Get_Sub_Length.of.GtLengthAppend.GeLength (by simp; omega)]
    rw [GetRotate.eq.Ite.of.GeLength.GtLength (by simp; omega) (by simp; omega)]
    simp_all
    split_ifs with h_lt
    ·
      simp [EqMin.of.Le (show (d + 1) ≤ s.length by omega)]
      simp only [GetElem.getElem]
      apply congrArg
      simp
      omega
    ·
      omega
  have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))) (d := ↑i - d) (i := t) (by simp; omega) (by simpa [h_get] using h_t)
  simp at h_length_slice
  simp
  rw [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength]
  rw [h_length_slice]
  simp_all
  exact h_t

private lemma ndarray_data_eq
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {s : List ℕ}
  {i : Fin s.length}
  {t : ℕ}
-- given
  (X : NDArray α s)
  (h : ↑i + 1 = s.length)
  (h_d : ↑i ≥ d)
  (h_i : ↑i = s.length - 1)
  (h_t : t < s[i]) :
-- imply
  SEq (Vector := fun n => Fin n → α)
    (Function.flatten
        (Function.getSliceFin
          (Function.splitAt (X.permuteTail (d + 1)).data (↑i - d + 1))
          (⟨t,
            ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).take (↑i - d + 1)).prod,
            (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'(by simp; omega)⟩ : Slice)))
    (Function.flatten
        (Function.getSliceFin
          (Function.splitAt X.data (↑i + 1))
          (⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice))) := by
-- proof
  have h_eraseIdx : (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).eraseIdx (↑i - d) = s.eraseIdx ↑i := by
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by simp; omega)]
    simp
    rw [EraseIdxRotate.eq.AppendEraseIdxDrop.of.GtLength_Add (by simp; omega)]
    conv_rhs => rw [EraseIdx.eq.Append_Drop_Add_1]
    rw [EqMin.of.Le (by omega)]
    simp [h_i]
    rw [@Nat.SubSub.eq.Sub_Add (b := 1)]
    rw [Add.comm (a := 1)]
    simp
    rw [AddAdd.eq.Add_Add]
    rw [EqAddSub.of.Ge (by omega)]
    simp
    rw [show 1 + d = d + 1 by omega]
    rw [EqAddSub.of.Ge (by omega)]
    simp
    have := Append_TakeDrop.eq.Take.of.Ge (s := s) (i := s.length - 1) (d := d) (by omega)
    rw [@Nat.SubSub.eq.Sub_Add (b := 1)] at this
    rwa [show 1 + d = d + 1 by omega] at this
  have h_get : (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'(by simp; omega) = s[i] := by
    rw [GetAppend.eq.Get_Sub_Length.of.GtLengthAppend.GeLength (by simp; omega)]
    rw [GetRotate.eq.Ite.of.GeLength.GtLength (by simp; omega) (by simp; omega)]
    simp_all
    split_ifs with h_lt
    ·
      simp [EqMin.of.Le (show (d + 1) ≤ s.length by omega)]
      simp only [GetElem.getElem]
      apply congrArg
      simp
      omega
    ·
      omega
  have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))) (d := ↑i - d) (i := t) (by simp; omega) (by simpa [h_get] using h_t)
  simp at h_length_slice
  let PS : List ℕ := s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)
  let D := ↑i - d
  have h_nFin := ndarray_len_eq h h_d h_i h_t
  apply SEq.of.All_EqGetS.Eq.fun h_nFin
  intro k
  have h_k := k.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_k
  have h_q := q.isLt
  have h_r := r.isLt
  let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
  simp at h_q h_k
  have h_D : D < PS.length := by simp [PS, D]; omega
  have h_tPS : t < PS[D]'h_D := by simpa [PS, D, h_get] using h_t
  have h_lenq := LengthSlice.eq.ProdTake.of.GtGet.GtLength
    (s := PS) (d := D) (i := t) h_D h_tPS
  simp [PS, D] at h_lenq
  rw [h_lenq] at h_q
  rw [h_length_slice, h_eraseIdx] at h_k
  have h_ltR : (k : ℕ) < (⟨t, (s.take (↑i + 1)).prod, s[i]⟩ : Slice).length (s.take (↑i + 1)).prod * (s.drop (↑i + 1)).prod := by
    simpa [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength _ h_t]
  let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_ltR
  let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
  have h_sub_min_eq : (d + 1) ⊓ s.length - 1 = d := by omega
  have h_sub_eq := ndarray_subEq h_d h
  have h_dropP := ndarray_dropP h_d h
  have h_prodP := ndarray_prodP h_d h
  have h_rN : (↑r : ℕ) < ((s.drop D).take d).prod := by rwa [← h_prodP]
  have h_q_divN : (↑q : ℕ) = ↑k / ((s.drop D).take d).prod := by rwa [← h_prodP]
  have h_r_modN : (↑r : ℕ) = ↑k % ((s.drop D).take d).prod := by rwa [← h_prodP]
  have h_prodQ := ndarray_prodQ h_d h
  have h_qN : (↑q : ℕ) < (s.take D).prod := by rwa [← h_prodQ]
  exact (ndarray_get_tail_left X h_tPS h_get h_dropP h_qr
      (ndarray_boundL (ndarray_ltL h h_d h_qN h_rN h_t))).trans
    ((ndarray_get_tail X h h_d h_i h_t h_rN h_q_divN h_r_modN h_q'_div h_r'_mod h_sub_min_eq h_sub_eq h_k
        (ndarray_ltL h h_d h_qN h_rN h_t)).trans
      (ndarray_get_tail_right (i := i) X h_nFin h_q'r' h_t
        (ndarray_boundR h h_t h_k h_q'_div h_r'_mod)).symm)
@[path]
private lemma main
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {i : Fin s.length}
-- given
  (h : i.val + 1 = s.length)
  (h_d : i ≥ d)
  (X : Tensor α s) :
-- imply
  (X.permute i (-d)).sum (i - d) ≃ X.sum i := by
-- proof
  simp [@Tensor.Permute.eq.Ite]
  have h_toNat := ToNatSub_Neg.eq.Add_1 d
  have := NeZero.pos d
  split_ifs with h_d0 h_pos? h_i0 h_i
  repeat omega
  rw [SumCast.eq.Cast_Sum.of.Eq]
  ·
    apply SEqCast.of.SEq.Eq
    ·
      rw [h_toNat]
      rw [Permute__Neg.eq.AppendTake__RotateDrop.of.Val.eq.SubLength_1 h_i]
    ·
      rw [h_toNat]
      unfold permuteTail Tensor.rotate
      simp
      rw [Sum.eq.Sum_Select]
      rw [Sum.eq.Sum_Select.of.GtLength (by simp; omega)]
      have h_eraseIdx : (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).eraseIdx (↑i - d) = s.eraseIdx ↑i := by
        rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by simp; omega)]
        simp
        rw [EraseIdxRotate.eq.AppendEraseIdxDrop.of.GtLength_Add (by simp; omega)]
        conv_rhs => rw [EraseIdx.eq.Append_Drop_Add_1]
        rw [EqMin.of.Le (by omega)]
        simp [h_i]
        rw [@Nat.SubSub.eq.Sub_Add (b := 1)]
        rw [Add.comm (a := 1)]
        simp
        rw [AddAdd.eq.Add_Add]
        rw [EqAddSub.of.Ge (by omega)]
        simp
        rw [show 1 + d = d + 1 by omega]
        rw [EqAddSub.of.Ge (by omega)]
        simp
        have := Append_TakeDrop.eq.Take.of.Ge (s := s) (i := s.length - 1) (d := d) (by omega)
        rw [@Nat.SubSub.eq.Sub_Add (b := 1)] at this
        rw [show 1 + d = d + 1 by omega] at this
        exact this
      have h_get : (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'(by simp; omega) = s[i] := by
        rw [GetAppend.eq.Get_Sub_Length.of.GtLengthAppend.GeLength (by simp; omega)]
        rw [GetRotate.eq.Ite.of.GeLength.GtLength (by simp; omega) (by simp; omega)]
        simp_all
        split_ifs with h_lt
        ·
          simp [EqMin.of.Le (show (d + 1) ≤ s.length by omega)]
          simp only [GetElem.getElem]
          apply congrArg
          simp
          omega
        ·
          omega
      apply SEqSumS.of.All_SEq.Eq.Eq h_eraseIdx h_get
      ·
        intro t
        have h_t := t.isLt
        simp [h_get] at h_t
        have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))) (d := ↑i - d) (i := t) (by simp; omega) (by simp)
        simp at h_length_slice
        apply SEq.of.SEqDataS.Eq h_eraseIdx
        ·
          rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
          conv_rhs => rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData]
          simp
          apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
          ·
            simp [List.Vector.length]
            have := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))) (d := ↑i - d) (i := t) (by simp; omega) (by simp)
            simp_all
          ·
            simp [List.Vector.length]
            rw [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength]
            simp_all
          ·
            apply SEq.of.All_EqGetS.Eq.fin
            ·
              intro k
              have h_k := k.isLt
              let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_k
              have h_q := q.isLt
              have h_r := r.isLt
              let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
              simp [List.Vector.length] at h_q h_k
              have := LengthSlice.eq.ProdTake.of.GtGet.GtLength (s := (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))) (d := ↑i - d) (i := t) (by simp; omega) (by simp)
              simp at this
              rw [this] at h_q
              rw [h_length_slice, h_eraseIdx] at h_k
              have h_lt : k < (⟨t, (X.data.splitAt (i + 1)).length, s[i.val]⟩ : Slice).length (s.take (i + 1)).prod * (s.drop (↑i + 1)).prod := by
                simpa [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength _ h_t]
              let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_lt
              have h_q' := q'.isLt
              simp [List.Vector.length] at h_q'
              let ⟨h_q'_div, h_r'_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_q'r'
              have h_prod := ProdTake.eq.MulProdTake.of.GtLength (show i < s.length by omega)
              have h_prod' := ProdTake.eq.MulProdTake.of.GtLength (show ↑i - d < (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).length by simp; omega)
              repeat rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (by assumption)]
              repeat rw [GetGetSlice.eq.Get.of.GtGet.GtLength (by grind) (by omega)]
              repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
              rw [GetCast.eq.Get.of.Eq.fin (by simp)]
              simp [h_get]
              simp [EqMin.of.Le (show (d + 1) ≤ s.length by omega)]
              simp [DropAppend.eq.Drop.of.LeLength (show (↑i - d + 1) ≥ (s.take (s.length - (d + 1))).length by simp; omega)] at ⊢ h_r h_q_div h_r_mod
              simp [show (↑i - d + 1 - (s.length - (d + 1))) = 1 by simp [h_i]; omega] at ⊢ h_r h_q_div h_r_mod
              have h_sub_min_eq : (d + 1) ⊓ s.length - 1 = d := by omega
              simp [h_sub_min_eq] at h_r h_q_div h_r_mod
              simp [TailRotate.eq.Take.of.EqLength_Add_1 (show (s.drop (s.length - (d + 1))).length = d + 1 by simp; omega)] at ⊢ h_r h_q_div h_r_mod
              have h_sub_eq : s.length - (d + 1) = i - d := by
                simp [h_i]
                omega
              simp [h_sub_eq] at ⊢ h_q h_r h_q_div h_r_mod
              rw [TakeAppend.eq.Take.of.GeLength (show (↑i - d) ≤ (s.take (i - d)).length by simp; omega)] at h_q
              rw [TakeTake.eq.Take] at h_q
              exact get_tail h h_d h_i X (↑t) (↑k) (↑q) (↑r) (↑q') (↑r') h_t h_q h_r h_q_div h_r_mod h_q'_div h_r'_mod h_sub_min_eq h_sub_eq h_k (by
                simp [h_sub_eq]
                simp only [ProdRotate.eq.Prod]
                rw [ProdDrop.eq.MulProdS s (i - d) d]
                rw [EqAddSub.of.Ge h_d]
                rw [Mul_Mul.eq.MulMul, MulMul.comm]
                apply AddMul.lt.Mul.of.Lt.Lt _ h_r
                rw [ProdDrop.eq.Get.of.EqLength_Add_1 h.symm]
                apply AddMul.lt.Mul.of.Lt.Lt h_q h_t)
            ·
              simp [List.Vector.length]
              rw [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength]
              rw [h_length_slice]
              simp_all
              exact h_t
  ·
    rw [h_toNat]
    rw [Permute__Neg.eq.AppendTake__RotateDrop.of.Val.eq.SubLength_1 h_i]
  ·
    omega

@[path]
private lemma ndarray
  [AddCommMonoid α]
  [NeZero (d : ℕ)]
  {i : Fin s.length}
-- given
  (h : i.val + 1 = s.length)
  (h_d : i ≥ d)
  (X : NDArray α s) :
-- imply
  (X.permute i (-d)).sum (i - d) ≃ X.sum i := by
-- proof
  simp [@Tensor.Permute.eq.Ite.ndarray]
  have h_toNat := ToNatSub_Neg.eq.Add_1 d
  have := NeZero.pos d
  split_ifs with h_d0 h_pos? h_i0 h_i
  repeat omega
  rw [SumCast.eq.Cast_Sum.of.Eq.ndarray]
  ·
    apply SEqCast.of.SEq.Eq
    ·
      rw [h_toNat]
      rw [Permute__Neg.eq.AppendTake__RotateDrop.of.Val.eq.SubLength_1 h_i]
    ·
      rw [h_toNat]
      have h_eraseIdx : (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).eraseIdx (↑i - d) = s.eraseIdx ↑i := by
        rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by simp; omega)]
        simp
        rw [EraseIdxRotate.eq.AppendEraseIdxDrop.of.GtLength_Add (by simp; omega)]
        conv_rhs => rw [EraseIdx.eq.Append_Drop_Add_1]
        rw [EqMin.of.Le (by omega)]
        simp [h_i]
        rw [@Nat.SubSub.eq.Sub_Add (b := 1)]
        rw [Add.comm (a := 1)]
        simp
        rw [AddAdd.eq.Add_Add]
        rw [EqAddSub.of.Ge (by omega)]
        simp
        rw [show 1 + d = d + 1 by omega]
        rw [EqAddSub.of.Ge (by omega)]
        simp
        have := Append_TakeDrop.eq.Take.of.Ge (s := s) (i := s.length - 1) (d := d) (by omega)
        rw [@Nat.SubSub.eq.Sub_Add (b := 1)] at this
        rwa [show 1 + d = d + 1 by omega] at this
      have h_get : (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'(by simp; omega) = s[i] := by
        rw [GetAppend.eq.Get_Sub_Length.of.GtLengthAppend.GeLength (by simp; omega)]
        rw [GetRotate.eq.Ite.of.GeLength.GtLength (by simp; omega) (by simp; omega)]
        simp_all
        split_ifs with h_lt
        ·
          simp [EqMin.of.Le (show (d + 1) ≤ s.length by omega)]
          simp only [GetElem.getElem]
          apply congrArg
          simp
          omega
        ·
          omega
      let A : Fin ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))[↑i - d]'(by simp; omega)) → NDArray α ((s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1)).eraseIdx (↑i - d)) :=
        fun t => (X.permuteTail (d + 1)).select ⟨↑i - d, by simp; omega⟩ t
      let B (t : Fin s[i]) : NDArray α (s.eraseIdx ↑i) := X.select i t
      rw [Sum.eq.Sum_Select.ndarray]
      rw [Sum.eq.Sum_Select.of.GtLength.ndarray (by simp; omega)]
      apply SEqSumS.of.All_SEq.Eq.Eq.ndarray (X := A) (Y := B) h_eraseIdx h_get
      ·
        intro t
        have h_t := t.isLt
        simp [h_get] at h_t
        have h_length_slice := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))) (d := ↑i - d) (i := t) (by simp; omega) (by simp)
        simp at h_length_slice
        apply SEq.of.SEqDataS.Eq.ndarray h_eraseIdx
        ·
          have h_sel_l := Tensor.DataSelect.as.FlattenGetSliceSplitAtData.ndarray
            (X := X.permuteTail (d + 1)) (d := ⟨↑i - d, by simp; omega⟩) (i := ⟨↑t, t.isLt⟩)
          have h_sel_r := Tensor.DataSelect.as.FlattenGetSliceSplitAtData.ndarray
            (X := X) (d := i) (i := ⟨(t : ℕ), h_get ▸ t.isLt⟩)
          simp only [A, B, GetElem.getElem]
          simp only [GetElem.getElem] at h_sel_l h_sel_r
          rw [SEq.cast.comm (V := fun n => Fin n → α) h_sel_l]
          rw [SEq.cast.comm (V := fun n => Fin n → α) h_sel_r]
          simp
          apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
          ·
            simp
            have := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength (s := (s.take (s.length - (d + 1)) ++ (s.drop (s.length - (d + 1))).rotate ((d + 1) ⊓ s.length - 1))) (d := ↑i - d) (i := t) (by simp; omega) (by simp)
            simp_all
          ·
            simp
            rw [MulLengthSlice_Mul.eq.ProdEraseIdx.of.GtGet.GtLength]
            simp_all
          ·
            exact ndarray_data_eq X h h_d h_i h_t
  ·
    rw [h_toNat]
    rw [Permute__Neg.eq.AppendTake__RotateDrop.of.Val.eq.SubLength_1 h_i]
  ·
    omega


-- created on 2025-11-16
-- updated on 2026-12-27
