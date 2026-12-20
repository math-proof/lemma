import Lemma.Tensor.SEqMulS
open Bool Tensor


/--
Commutativity of `Tensor.mul` when both arguments have the same shape.
-/
@[path]
private lemma main
  [CommMagma α]
-- given
  (A B : Tensor α s) :
-- imply
  A.mul B = B.mul A := by
-- proof
  apply Eq.of.SEq
  apply SEqMulS

@[path]
private lemma ndarray
  [CommMagma α]
-- given
  (A B : NDArray α s) :
-- imply
  A.mul B = B.mul A := by
-- proof
  simp only [NDArray.mul, NDArray.mk.injEq]
  funext i
  split_ifs with h
  · rfl
  · exact _root_.mul_comm _ _


-- created on 2026-09-06
-- updated on 2026-12-20
