import Instance.Data.Tensor.Tensor


@[path]
private lemma main
-- given
  (h : s = [])
  (X : Tensor α s) :
-- imply
  X.length = 0 := by
-- proof
  subst h
  simp [Tensor.length]

@[path]
private lemma ndarray
-- given
  (h : s = [])
  (X : NDArray α s) :
-- imply
  X.length = 0 := by
-- proof
  subst h
  simp [NDArray.length]


-- created on 2025-06-24
-- updated on 2026-11-30
