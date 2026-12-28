module
public import Instance.Add.Tensor


@[path]
private lemma main
  [Add α]
-- given
  (A B : Tensor α s) :
-- imply
  (A + B).data = A.data + B.data := by
-- proof
  rfl

@[path]
private lemma ndarray
  [Add α]
-- given
  (A B : NDArray α s) :
-- imply
  (A + B).data = A.data + B.data := by
-- proof
  rfl


-- created on 2025-06-22
-- updated on 2026-12-28
