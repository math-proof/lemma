import Lemma.Tensor.XEq.is.XEqDataS
import Lemma.Vector.XEq.of.Eq
open Tensor Vector


@[path]
private lemma main
  [XEq α]
  {A B : Tensor α s}
-- given
  (h : A = B) :
-- imply
  A ≈ B := by
-- proof
  apply XEq.of.XEqDataS
  exact Vector.XEq.of.Eq (EqDataS.of.Eq h)

@[path]
private lemma ndarray
  [XEq α]
  {A B : NDArray α s}
-- given
  (h : A = B) :
-- imply
  A ≈ B := by
-- proof
  subst h
  exact Setoid.refl A


-- created on 2026-07-29
-- updated on 2026-12-14
