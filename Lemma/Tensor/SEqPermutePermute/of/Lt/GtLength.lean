import Lemma.Tensor.SEqPermutePermute.of.GtLength_Add
open Nat Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_j : s.length > j)
  (h : i < j)
  (X : Tensor α s) :
-- imply
  let d := j - i
  (X.permute ⟨i, by linarith⟩ d).permute ⟨j, by simpa⟩ (-d) ≃ X := by
-- proof
  intro d
  have := SEqPermutePermute.of.GtLength_Add (s := s) (i := i) (d := d) (by simpa [d, Nat.add_sub_cancel' (Nat.le_of_lt h)] using h_j) X
  simp [d] at this ⊢
  symm
  apply this.symm.trans
  apply SEqPermuteS.of.SEq.Eq.Eq.GtLength _ _ (by rfl) (by rfl)
  apply EqAdd_Sub.of.Ge
  omega

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h_j : s.length > j)
  (h : i < j)
  (X : NDArray α s) :
-- imply
  let d := j - i
  (X.permute ⟨i, by linarith⟩ d).permute ⟨j, by simpa⟩ (-d) ≃ X := by
-- proof
  intro d
  have := SEqPermutePermute.of.GtLength_Add.ndarray (s := s) (i := i) (d := d) (by simpa [d, Nat.add_sub_cancel' (Nat.le_of_lt h)] using h_j) X
  simp [d] at this ⊢
  symm
  apply this.symm.trans
  apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ _ (by rfl) (by rfl)
  apply EqAdd_Sub.of.Ge
  omega


-- created on 2025-10-12
-- updated on 2026-12-24
