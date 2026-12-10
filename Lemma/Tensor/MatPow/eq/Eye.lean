import Instance.LinearAlgebra.Matrix.Matpow


/--
attribute generated:
- [path](?lemma=Tensor.MatPow.eq.Eye)
- [subst 0](?lemma=Tensor.MatPow.eq.Eye.of.Eq_0)
-/
@[path, subst 0]
private lemma main
  [CommRing α] [CharZero α]
  {n : ℕ}
  {M : Tensor α [n, n]} :
-- imply
  M ^ (0 : ℤ) = Tensor.eye n := by
-- proof
  simp [HPow.hPow, Tensor.MatPow, Tensor.matProd]

@[path, subst 0]
private lemma ndarray
  [CommRing α] [CharZero α]
  {n : ℕ}
  {M : NDArray α [n, n]} :
-- imply
  M ^ (0 : ℤ) = NDArray.eye n := by
-- proof
  simp [HPow.hPow, NDArray.MatPow, NDArray.matProd]


-- created on 2026-09-17
-- updated on 2026-12-10
