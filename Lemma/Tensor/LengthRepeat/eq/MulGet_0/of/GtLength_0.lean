import Lemma.Tensor.LengthRepeat.eq.Mul_Get_0.of.GtLength_0
open Tensor Nat


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  (X.repeat ⟨0, h⟩ n).length = s[0] * n := by
-- proof
  rw [LengthRepeat.eq.Mul_Get_0.of.GtLength_0]
  apply mul_comm

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  (X.repeat ⟨0, h⟩ n).length = s[0] * n := by
-- proof
  rw [LengthRepeat.eq.Mul_Get_0.of.GtLength_0.ndarray]
  apply mul_comm


-- created on 2025-07-10
-- updated on 2026-12-13
