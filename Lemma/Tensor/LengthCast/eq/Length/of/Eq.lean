import Instance.Data.Tensor.Tensor


@[path]
private lemma main
-- given
  (h_s : s = s')
  (X : Tensor α s) :
-- imply
  (cast (congrArg (Tensor α) h_s) X).length = X.length := by
-- proof
  aesop

@[path]
private lemma ndarray
-- given
  (h_s : s = s')
  (X : NDArray α s) :
-- imply
  (cast (congrArg (NDArray α) h_s) X).length = X.length := by
-- proof
  aesop


-- created on 2026-07-03
-- updated on 2026-12-09
