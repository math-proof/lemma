import Lemma.Tensor.SEqPermuteTailS.of.SEq.Eq
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α s)
  (h_i : i = i') :
-- imply
  X.permuteTail i ≃ X.permuteTail i' := by
-- proof
  apply SEqPermuteTailS.of.SEq.Eq h_i
  exact ⟨rfl, HEq.rfl⟩

@[path]
private lemma ndarray
-- given
  (X : NDArray α s)
  (h_i : i = i') :
-- imply
  X.permuteTail i ＝ X.permuteTail i' := by
-- proof
  apply SEqPermuteTailS.of.SEq.Eq.ndarray h_i
  change SEq _ _
  exact ⟨rfl, HEq.rfl⟩


-- created on 2026-04-16
-- updated on 2026-12-20
