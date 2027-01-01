import Lemma.Tensor.MatProd.eq.DotMatProd
import Instance.LinearAlgebra.Matrix.Matpow
import Def.Tensor.Tensor.Nat
open Tensor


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
  M ^ (0 : ℤ) = Tensor.eye n :=
-- proof
  MatProd.eq.DotMatProd.zero (fun _ => M)

@[path, subst 0]
private lemma ndarray
  [CommRing α] [CharZero α]
  {n : ℕ}
  {M : NDArray α [n, n]} :
-- imply
  M ^ (0 : ℤ) = NDArray.eye n :=
-- proof
  MatProd.eq.DotMatProd.zero_nd (fun _ => M)


-- created on 2026-09-17
-- updated on 2026-12-29
