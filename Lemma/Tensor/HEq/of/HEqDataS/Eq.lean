import Structure.Data.Tensor.Defs


@[path]
private lemma main
  {s s' : List ℕ}
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_s : s = s')
  (h : A.data ≍ B.data) :
-- imply
  A ≍ B := by
-- proof
  subst h_s
  apply heq_of_eq
  cases A
  cases B
  congr
  apply eq_of_heq h

@[path]
private lemma ndarray
  {s s' : List ℕ}
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_s : s = s')
  (h : A.data ≍ B.data) :
-- imply
  A ≍ B := by
-- proof
  subst h_s
  apply heq_of_eq
  cases A
  cases B
  congr
  apply eq_of_heq h


-- created on 2025-07-24
-- updated on 2026-12-08
