module
public import Instance.Mul.Tensor


@[path]
private lemma main
  [Mul α]
-- given
  (A B : Tensor α s) :
-- imply
  (A * B).data = A.data * B.data := by
-- proof
  rfl

@[path]
private lemma ndarray
  [Mul α]
-- given
  (A B : NDArray α s) :
-- imply
  (A * B).data = A.data * B.data := by
-- proof
  rfl


-- created on 2025-05-02
-- updated on 2026-12-28
