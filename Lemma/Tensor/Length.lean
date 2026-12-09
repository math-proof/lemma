import Instance.Data.Tensor.Tensor


@[path]
private lemma main
-- given
  (A B : Tensor α s) :
-- imply
  A.length = B.length := by
-- proof
  cases s <;>
  ·
    simp [Tensor.length]

@[path]
private lemma ndarray
-- given
  (A B : NDArray α s) :
-- imply
  A.length = B.length := by
-- proof
  cases s <;>
  ·
    simp [NDArray.length]


-- created on 2025-10-08
-- updated on 2026-12-09
