import Instance.Data.Tensor.Tensor


@[path]
private lemma main
  [SubNegMonoid α]
-- given
  (A B : Tensor α s) :
-- imply
  (A - B).data = A.data - B.data :=
-- proof
  rfl

@[path]
private lemma ndarray
  [SubNegMonoid α]
-- given
  (A B : NDArray α s) :
-- imply
  (A - B).data = A.data - B.data :=
-- proof
  rfl


-- created on 2025-12-04
-- updated on 2026-11-29
