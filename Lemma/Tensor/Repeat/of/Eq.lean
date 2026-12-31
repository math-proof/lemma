import Def.Tensor.Tensor_Set.Nat.FinLength


@[path]
private lemma main
  {A B : Tensor α s}
-- given
  (h : A = B)
  (n : ℕ)
  (d : Fin s.length) :
-- imply
  A.repeat d n = B.repeat d n := by
-- proof
  subst h
  simp

@[path]
private lemma ndarray
  {A B : NDArray α s}
-- given
  (h : A = B)
  (n : ℕ)
  (d : Fin s.length) :
-- imply
  A.repeat d n = B.repeat d n := by
-- proof
  subst h
  simp


-- created on 2026-01-10
-- updated on 2026-12-11
