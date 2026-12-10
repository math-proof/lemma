import Theorem.Data.Tensor.Functions


@[path]
private lemma main
  [Neg α]
-- given
  (X : Tensor α s) :
-- imply
  (-X).length = X.length := by
-- proof
  cases s <;>
  · 
    simp [Tensor.length]

@[path]
private lemma ndarray
  [Neg α]
-- given
  (X : NDArray α s) :
-- imply
  (-X).length = X.length := by
-- proof
  cases s <;>
  ·
    simp [NDArray.length]


-- created on 2025-10-08
-- updated on 2026-12-10
