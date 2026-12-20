import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.LengthSlice.eq.One.of.Lt
import Lemma.List.ProdTake_1.eq.Get_0.of.GtLength_0
import Lemma.Nat.Div.eq.Zero.of.Lt
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Tensor.DataGet.eq.GetUnflattenData
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetGetSlice.eq.Get.of.GtGet.GtLength
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool Fin List Nat Tensor Vector Set


/--
attribute generated:
- [path](?lemma=Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0)
- [comm](?lemma=Tensor.Get.as.Select_0.of.GtGet_0.GtLength_0)
- [cast](?lemma=Tensor.Select_0.eq.Cast_Get.of.GtGet_0.GtLength_0)
-/
@[path, comm, cast]
private lemma main
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (X : Tensor α s) :
-- imply
  X.select ⟨0, h_s⟩ ⟨i, by aesop⟩ ≃ X.get ⟨i, by simpa [Length.eq.Get_0.of.GtLength_0 h_s]⟩ := by
-- proof
  unfold Tensor.select
  apply SEq.of.SEqDataS.Eq (by simp)
  simp
  apply SEqCast.of.SEq.Eq (MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (d := 0) h_s h_i)
  apply SEq.of.All_EqGetS.Eq.fin (by simpa using MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp (d := 0) h_s h_i)
  intro t
  have h_cons : ∃ n s', s = n :: s' := by
    match s with
    | [] =>
      exfalso
      simp at h_s
    | n :: s' =>
      exact ⟨n, s', rfl⟩
  obtain ⟨n, s', hs⟩ := h_cons
  subst hs
  let s := n :: s'
  have h_t := t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
  let ⟨h_q_div, h_r_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qr
  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  rw [GetGetSlice.eq.Get.of.GtGet.GtLength h_s h_i]
  have h_prod := ProdTake_1.eq.Get_0.of.GtLength_0 h_s
  have h_slice_nat : (⟨↑i, (s.take 1).prod, s[0]⟩ : Slice).length (s.take 1).prod = 1 := by
    rw [h_prod]
    exact LengthSlice.eq.One.of.Lt (n := s[0]) h_i
  have h_t_lt : ↑t < (s.drop 1).prod := calc
    _ < (⟨↑i, (s.take 1).prod, s[0]⟩ : Slice).length (s.take 1).prod * (s.drop 1).prod := h_t
    _ = (s.drop 1).prod := by rw [h_slice_nat, one_mul]
  have h_qval : (q : ℕ) = 0 := calc
    _ = ↑t / (s.drop 1).prod := h_q_div
    _ = 0 := Div.eq.Zero.of.Lt h_t_lt
  have h_idx : q.val * s[0] + i = i := by simp [h_qval]
  have h_get_idx :
    (X.data.splitAt 1).get ⟨q.val * s[0] + i, by grind⟩ =
      (X.data.splitAt 1).get ⟨i, by grind⟩ := by
    congr 1
    exact Fin.eq_of_val_eq h_idx
  rw [h_get_idx]
  simp only [GetElem.getElem]
  rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  erw [DataGet.eq.GetUnflattenData.fin]
  erw [GetUnflatten.eq.Get_AddMul.fin]
  congr 1
  apply Fin.eq_of_val_eq
  simp [h_qval, h_qr]

@[path, comm, cast]
private lemma ndarray
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (X : NDArray α s) :
-- imply
  X.select ⟨0, h_s⟩ ⟨i, by aesop⟩ ≃ X.get ⟨i, by simpa [Length.eq.Get_0.of.GtLength_0.ndarray h_s]⟩ := by
-- proof
  cases s with
  | nil => simp at h_s
  | cons n s' =>
    have h_i' : i < n := by simpa using h_i
    apply SEq.of.SEqDataS.Eq.ndarray (by simp)
    apply SEq.of.All_EqGetS.Eq.fun (h_n := by simp)
    intro t
    simp only [GetElem.fin]
    simp only [NDArray.select, NDArray.get, Fin.val_mk]
    let sl : Slice := ⟨i, ((n :: s').take (0 + 1)).prod, (n :: s').get ⟨0, h_s⟩⟩
    have h_sl : sl.length ((n :: s').take (0 + 1)).prod = 1 := by
      simp only [sl, Nat.zero_add]
      simpa using LengthSlice.eq.One.of.Lt (n := n) h_i'
    let q : Fin (sl.length ((n :: s').take (0 + 1)).prod) := ⟨0, by rw [h_sl]; omega⟩
    have h_shape : sl.length ((n :: s').take (0 + 1)).prod * ((n :: s').drop (0 + 1)).prod = ((n :: s').eraseIdx ((⟨0, h_s⟩ : Fin (n :: s').length) : ℕ)).prod := by
      rw [h_sl]
      simp
    rw [GetCast.eq.Get.of.Eq.fun (h := h_shape)]
    change Function.flatten (Function.getSliceFin (Function.splitAt X.data (0 + 1)) sl) (Fin.cast h_shape.symm t) = _
    have h_n : ((n :: s').eraseIdx ((⟨0, h_s⟩ : Fin (n :: s').length) : ℕ)).prod = ((n :: s').drop (0 + 1)).prod := by simp
    let r : Fin ((n :: s').drop (0 + 1)).prod := Fin.cast h_n t
    have flatten_at : ∀ {m n : ℕ} (v : Fin m → Fin n → α) (idx : Fin (m * n))
      (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val),
      Function.flatten v idx = v q r := by
      intro m n v idx q r h
      have h_k : idx = finProdFinEquiv (q, r) := by
        apply Fin.ext
        simp [h, Nat.mul_comm, Nat.add_comm]
      simp [h_k, Function.flatten, Equiv.symm_apply_apply]
    have h_t : (Fin.cast h_shape.symm t).val = q.val * ((n :: s').drop (0 + 1)).prod + r.val := by
      rw [Fin.val_cast, Fin.val_cast]
      simp [q]
    rw [flatten_at _ (Fin.cast h_shape.symm t) q r h_t]
    have h_gs := GetGetSlice.eq.Get.of.GtGet.GtLength.fun (s := n :: s') (d := 0) (j := i)
      h_s h_i (v := Function.splitAt X.data (0 + 1)) (i := q)
    simp only [GetElem.getElem] at h_gs
    rw [h_gs]
    simp only [Function.splitAt, q, Nat.zero_mul, Nat.zero_add]
    apply congrArg X.data
    apply Fin.ext
    simp only [r, List.drop_one, List.tail_cons, Fin.val_cast]
    rw [Nat.mul_comm s'.prod i, Nat.add_comm]


-- created on 2025-10-05
-- updated on 2026-12-20
