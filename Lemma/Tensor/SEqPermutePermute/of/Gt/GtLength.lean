import Lemma.Tensor.SEqPermutePermute__Neg.of.GtLength_Add
open Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h_i : s.length > i)
  (h : i > j)
  (X : Tensor α s) :
-- imply
  let d := i - j
  (X.permute ⟨i, by linarith⟩ (-d)).permute ⟨j, by simp; omega⟩ d ≃ X := by
-- proof
  intro d
  have := SEqPermutePermute__Neg.of.GtLength_Add (s := s) (i := j) (d := d) (by omega) X
  simp [d] at this ⊢
  symm
  apply this.symm.trans
  apply SEqPermuteS.of.SEq.Eq.Eq.GtLength _ rfl rfl
  apply SEqPermuteS.of.SEq.Eq.Eq.GtLength _ _ rfl
  .
    rfl
  .
    grind

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h_i : s.length > i)
  (h : i > j)
  (X : NDArray α s) :
-- imply
  let d := i - j
  (X.permute ⟨i, by linarith⟩ (-d)).permute ⟨j, by simp; omega⟩ d ≃ X := by
-- proof
  intro d
  have := SEqPermutePermute__Neg.of.GtLength_Add.ndarray (s := s) (i := j) (d := d) (by omega) X
  simp [d] at this ⊢
  symm
  apply this.symm.trans
  apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ rfl rfl
  apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ _ rfl
  .
    rfl
  .
    grind


-- created on 2025-10-25
-- updated on 2026-12-23
