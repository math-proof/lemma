import Lemma.Tensor.HEq.of.HEqDataS.Eq
import Lemma.Vector.HEq.SEq
open Tensor Bool Vector


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_s : s = s')
  (h : A.data ≃ B.data) :
-- imply
  A ≍ B := by
-- proof
  apply HEq.of.HEqDataS.Eq h_s
  apply HEq.SEq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_s : s = s')
  (h : Function.SEq A.data B.data) :
-- imply
  A ≍ B := by
-- proof
  apply HEq.of.HEqDataS.Eq.ndarray h_s
  exact HEq.SEq (V := fun k => Fin k → α) h


-- created on 2025-07-24
-- updated on 2026-12-14
