import Theorem.Data.Set.Sets
import Lemma.Bool.Eq.is.Eq.Eq
import Lemma.List.GetPermute__Neg.eq.Ite.of.GtLength
import Lemma.List.GetPermute.eq.Ite.of.GtLength.GtLength
import Lemma.List.GetElem.eq.None.of.LeLength
open Bool List Nat


@[path]
private lemma main
  {s : List α}
-- given
  (h : i ∈ Ioo j s.length) :
-- imply
  let d := i - j
  have h_Ltj := h.left.trans h.right
  (s.permute ⟨i, h.right⟩ (-d)).permute ⟨j, by simp [h_Ltj]⟩ d = s := by
-- proof
  let ⟨h_ij, h_j⟩ := h
  intro d h_Ltj
  ext k x
  if h_k_length : k < s.length then
    simp [h_k_length]
    apply Eq.is.Eq.Eq
    rw [GetPermute.eq.Ite.of.GtLength.GtLength (by simp; omega) (by simp; grind)]
    split_ifs <;>
    ·
      try simp
      rw [GetPermute__Neg.eq.Ite.of.GtLength]
      repeat grind
  else
    simp at h_k_length
    repeat rw [GetElem.eq.None.of.LeLength]
    repeat simpa


-- created on 2025-10-25
-- updated on 2026-12-14
