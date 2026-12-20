import Lemma.Tensor.SEqPermuteHeadS.of.SEq.Eq
import Theorem.SEq.SEq.Type
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α s)
  (h_i : i = i') :
-- imply
  X.permuteHead i ≃ X.permuteHead i' := by
-- proof
  apply SEqPermuteHeadS.of.SEq.Eq h_i
  rfl

@[path]
private lemma ndarray
-- given
  (X : NDArray α s)
  (h_i : i = i') :
-- imply
  X.permuteHead i ＝ X.permuteHead i' := by
-- proof
  apply Tensor.SEqPermuteHeadS.of.SEq.Eq.ndarray h_i
  change SEq _ _
  exact ⟨rfl, HEq.rfl⟩


-- created on 2026-04-16
-- updated on 2026-12-20
