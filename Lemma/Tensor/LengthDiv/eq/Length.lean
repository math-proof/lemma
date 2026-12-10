import Instance.Data.Tensor.Tensor


@[path]
private lemma main
  [Div α]
-- given
  (A B : Tensor α s) :
-- imply
  (A / B).length = B.length := by
-- proof
  cases s <;>
  ·
    simp [Tensor.length]

@[path]
private lemma ndarray
  [Div α]
-- given
  (A B : NDArray α s) :
-- imply
  (A / B).length = B.length := by
-- proof
  cases s <;>
  ·
    simp [NDArray.length]

@[path]
private lemma left
  [Div α]
-- given
  (A B : Tensor α s) :
-- imply
  (A / B).length = A.length := by
-- proof
  cases s <;>
  ·
    simp [Tensor.length]

@[path]
private lemma ndarray_left
  [Div α]
-- given
  (A B : NDArray α s) :
-- imply
  (A / B).length = A.length := by
-- proof
  cases s <;>
  ·
    simp [NDArray.length]


-- created on 2025-10-08
-- updated on 2026-12-10
