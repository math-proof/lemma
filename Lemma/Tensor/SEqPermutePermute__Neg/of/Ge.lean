import Lemma.Tensor.SEqPermutePermute__Neg.of.GtLength_Add
open Tensor Nat


@[path]
private lemma main
  {s : List ℕ}
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i ≥ d)
  (X : Tensor α s) :
-- imply
  (X.permute i (-d)).permute ⟨i - d, by simp; omega⟩ d ≃ X := by
-- proof
  have := SEqPermutePermute__Neg.of.GtLength_Add (i := i - d) (d := d) (by omega) X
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
  (X.permute i (-d)).permute ⟨i - d, by simp; omega⟩ d ≃ X := by
-- proof
  have := SEqPermutePermute__Neg.of.GtLength_Add.ndarray (i := i - d) (d := d) (by omega) X
  symm
  apply this.symm.trans
  repeat apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ (by omega) rfl
  rfl


-- created on 2025-10-30
-- updated on 2026-12-23
