import Instance.Data.Tensor.Tensor


@[path]
private lemma main
-- given
  (X : Tensor α []) :
-- imply
  X.length = 0 := by
-- proof
  simp [Tensor.length]

@[path]
private lemma ndarray
-- given
  (X : NDArray α []) :
-- imply
  X.length = 0 := by
-- proof
  simp [NDArray.length]


-- created on 2025-06-24
-- updated on 2026-11-30
