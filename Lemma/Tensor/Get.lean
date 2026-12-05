import Instance.Data.Tensor.Tensor


@[path]
private lemma main
  {X : Tensor α s}
-- given
  (i : Fin X.length) :
-- imply
  X.get i = X[i] := by
-- proof
  rfl

@[path]
private lemma ndarray
  {X : NDArray α s}
-- given
  (i : Fin X.length) :
-- imply
  X.get i = X[i] := by
-- proof
  rfl


-- created on 2025-07-12
-- updated on 2026-12-05
