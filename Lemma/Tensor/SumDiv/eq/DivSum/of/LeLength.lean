import Lemma.Tensor.CastDiv.eq.DivCast.of.Eq
import Lemma.Tensor.SEqSum.of.LeLength
open List Nat Tensor


@[path]
private lemma main
  [DivisionSemiring α]
-- given
  (h : s.length ≤ d)
  (X : Tensor α s)
  (n : Tensor α []) :
-- imply
  (X / n).sum d = X.sum d / n := by
-- proof
  rw [Sum.eq.Cast.of.LeLength (by grind)]
  conv_rhs => rw [Sum.eq.Cast.of.LeLength (by grind)]
  rw [CastDiv.eq.DivCast.of.Eq]
  apply (List.eraseIdx_of_length_le h).symm

@[path]
private lemma ndarray
  [DivisionSemiring α]
-- given
  (h : s.length ≤ d)
  (X : NDArray α s)
  (n : NDArray α []) :
-- imply
  (X / n).sum d = X.sum d / n := by
-- proof
  rw [Sum.eq.Cast.of.LeLength.ndarray h]
  conv_rhs => rw [Sum.eq.Cast.of.LeLength.ndarray h]
  exact CastDiv.eq.DivCast.of.Eq.ndarray (List.eraseIdx_of_length_le h).symm X n


-- created on 2025-09-25
-- updated on 2026-12-29
