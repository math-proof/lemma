import Lemma.Tensor.LengthPermute.eq.Length.of.GtVal_0
open Tensor


@[path]
private lemma main
  {i : Fin s.length}
  {d : ℤ}
-- given
  (h_i : i.val > 0)
  (h_d : d ≥ 0)
  (X : Tensor α s) :
-- imply
  (X.permute i d).length = X.length := by
-- proof
  have := LengthPermute.eq.Length.of.GtVal_0 h_i X d.toNat
  rwa [Int.EqToNat.of.Ge_0] at this

@[path]
private lemma ndarray
  {i : Fin s.length}
  {d : ℤ}
-- given
  (h_i : i.val > 0)
  (h_d : d ≥ 0)
  (X : NDArray α s) :
-- imply
  (X.permute i d).length = X.length := by
-- proof
  have := LengthPermute.eq.Length.of.GtVal_0.ndarray h_i X d.toNat
  rwa [Int.EqToNat.of.Ge_0 h_d] at this


-- created on 2026-07-04
-- updated on 2026-12-17
