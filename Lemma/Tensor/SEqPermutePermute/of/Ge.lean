import Lemma.Tensor.SEqPermutePermute.of.GtLength_Add
open Tensor


@[path]
private lemma main
  {s : List ℕ}
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i ≥ d)
  (X : Tensor α s) :
-- imply
  (X.permute ⟨i - d, by omega⟩ d).permute ⟨i, by simp⟩ (-d) ≃ X := by
-- proof
  have := SEqPermutePermute.of.GtLength_Add (i := i - d) (d := d) (by simp [Nat.sub_add_cancel h]) X
  symm
  apply this.symm.trans
  repeat apply SEqPermuteS.of.SEq.Eq.Eq.GtLength _ (by omega) rfl
  rfl

@[path]
private lemma ndarray
  {s : List ℕ}
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i ≥ d)
  (X : NDArray α s) :
-- imply
  (X.permute ⟨i - d, by omega⟩ d).permute ⟨i, by simp⟩ (-d) ≃ X := by
-- proof
  have := SEqPermutePermute.of.GtLength_Add.ndarray (i := i - d) (d := d) (by simp [Nat.sub_add_cancel h]) X
  symm
  apply this.symm.trans
  repeat apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ (by omega) rfl
  rfl


-- created on 2025-10-30
-- updated on 2026-12-24
