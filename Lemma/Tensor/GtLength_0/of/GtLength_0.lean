module
public import Def.Data.Tensor.Defs


@[path]
private lemma main
  {X : Tensor α s}
-- given
  (h : X.length > 0) :
-- imply
  s.length > 0 := by
-- proof
  by_contra h'
  simp at h'
  simp [Tensor.length] at h
  cases s
  contradiction
  simp_all

@[path]
private lemma ndarray
  {X : NDArray α s}
-- given
  (h : X.length > 0) :
-- imply
  s.length > 0 := by
-- proof
  cases s with
  | nil => simp [NDArray.length] at h
  | cons _ _ => simp


-- created on 2025-06-14
-- updated on 2026-12-08
