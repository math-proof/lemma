import Instance.LinearAlgebra.Matrix.Matpow
import Lemma.Tensor.EqMatProd
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.MatPow.eq.Inv)
- [subst 1](?lemma=Tensor.MatPow.eq.Inv.of.Eq_1)
-/
@[path, subst 1]
private lemma main
  [CommRing α] [CharZero α]
  {n : ℕ}
  {M : Tensor α [n, n]} :
-- imply
  M ^ (-1 : ℤ) = M.inv :=
-- proof
  EqMatProd M.inv

@[path, subst 1]
private lemma ndarray
  [CommRing α] [CharZero α]
  {n : ℕ}
  {M : NDArray α [n, n]} :
-- imply
  M ^ (-1 : ℤ) = M.inv :=
-- proof
  EqMatProd.ndarray M.inv


-- created on 2026-09-17
-- updated on 2026-12-30
