import Theorem.Data.Tensor.Functions


@[path]
private lemma main
  [Inv α]
-- given
  (X : Tensor α s) :
-- imply
  (X⁻¹).length = X.length := by
-- proof
  cases s <;>
  · 
    simp [Tensor.length]

@[path]
private lemma ndarray
  [Inv α]
-- given
  (X : NDArray α s) :
-- imply
  (X⁻¹).length = X.length := by
-- proof
  cases s <;>
  ·
    simp [NDArray.length]


-- created on 2025-10-08
-- updated on 2026-12-10
