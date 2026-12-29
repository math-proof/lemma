module
public import Def.Data.Tensor.Defs


@[path]
private lemma main
-- given
  (X : Tensor α (n :: s)) :
-- imply
  X.length = n := by
-- proof
  simp [Tensor.length]

@[path]
private lemma ndarray
-- given
  (X : NDArray α (n :: s)) :
-- imply
  X.length = n := by
-- proof
  simp [NDArray.length]


-- created on 2025-12-08
-- updated on 2026-12-29
