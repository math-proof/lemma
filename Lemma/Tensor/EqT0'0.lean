import Lemma.Tensor.Transpose0.eq.Zero
open Tensor


@[path]
private lemma main
  [Zero α]
  {s : List ℕ} :
-- imply
  (0 : Tensor α s).T = 0 := by
-- proof
  simp [Tensor.T, Transpose0.eq.Zero]

@[path]
private lemma ndarray
  [Zero α]
  {s : List ℕ} :
-- imply
  (0 : NDArray α s).T = 0 := by
-- proof
  simp [NDArray.T, Transpose0.eq.Zero.ndarray]


-- created on 2026-09-16
-- updated on 2026-12-20
