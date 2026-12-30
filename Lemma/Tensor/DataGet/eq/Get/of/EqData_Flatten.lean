import Instance.Data.Tensor.Tensor
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.GetVal.eq.Get.of.Lt
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetSplitAt_1.eq.GetUnflatten.of.Lt
import Lemma.Vector.EqUnflattenFlatten
open Vector


@[path]
private lemma main
  {v : List.Vector (List.Vector α s.prod) n}
  {X : Tensor α (n :: s)}
-- given
  (h : X.data = v.flatten)
  (i : Fin n) :
-- imply
  X[i].data = v[i] := by
-- proof
  simp [GetElem.getElem]
  simp [Tensor.get]
  have h_i := i.isLt
  simp [Tensor.toVector]
  simp [GetElem.getElem]
  rw [h]
  unfold List.Vector.flatten
  simp [List.Vector.get]
  simp [GetVal.eq.Get.of.Lt (show i.val < v.length by simp)]
  simp [GetElem.getElem]
  simp [GetCast.eq.Get.of.Eq.fin]
  erw [GetMap.eq.UFnGet.fin]
  erw [GetSplitAt_1.eq.GetUnflatten.of.Lt.fin (by grind)]
  congr
  conv_rhs => rw [Eq_UnflattenFlatten v]
  congr

@[path]
private lemma ndarray
  {v : Fin n → (Fin s.prod → α)}
  {X : NDArray α (n :: s)}
-- given
  (h : X.data = v.flatten)
  (i : Fin n) :
-- imply
  X[i].data = v[i] := by
-- proof
  funext j
  simp only [GetElem.getElem, NDArray.get, NDArray.toVector]
  rw [h]
  obtain hs | hs := Nat.eq_zero_or_pos s.prod
  ·
    exact Fin.elim0 (hs ▸ j)
  ·
    have hlt : i.val * s.prod + j.val < n * s.prod := by
      have h1 : i.val * s.prod + j.val < i.val * s.prod + s.prod :=
        Nat.add_lt_add_left j.isLt _
      have h2 : i.val * s.prod + s.prod = (i.val + 1) * s.prod :=
        (Nat.succ_mul i.val s.prod).symm
      have h3 : (i.val + 1) * s.prod ≤ n * s.prod :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
      calc
        _ < i.val * s.prod + s.prod := h1
        _ = (i.val + 1) * s.prod := h2
        _ ≤ n * s.prod := h3
    let k : Fin (n * s.prod) := ⟨i.val * s.prod + j.val, hlt⟩
    have hdiv : k.divNat = i := by
      apply Fin.ext
      simp only [Fin.divNat, k, Fin.val_mk]
      rw [Nat.mul_comm i.val s.prod, Nat.mul_add_div hs,
        Nat.div_eq_of_lt (show j.val < s.prod from j.isLt), Nat.add_zero]
    have hmod : k.modNat = j := by
      apply Fin.ext
      simp only [Fin.modNat, k, Fin.val_mk]
      rw [Nat.mul_comm i.val s.prod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (show j.val < s.prod from j.isLt)]
    change v.flatten k = v[i][j]
    rw [Function.flatten]
    simp only [finProdFinEquiv_symm_apply, hdiv, hmod]
    rfl


-- created on 2025-05-26
-- updated on 2026-12-30
