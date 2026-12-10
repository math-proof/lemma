import Instance.Data.Tensor.Defs.Part2


@[path]
private lemma main
  [Mul α]
  {A B : Tensor α s}
-- given
  (h : A = B)
  (x : α) :
-- imply
  A * x = B * x := by
-- proof
  rw [h]

@[path]
private lemma ndarray
  [Mul α]
  {A B : NDArray α s}
-- given
  (h : A = B)
  (x : α) :
-- imply
  A * x = B * x := by
-- proof
  rw [h]


-- created on 2025-12-01
-- updated on 2026-12-11
