import Lemma.Vector.GtExp_0
import Instance.Data.Tensor.Exp
open Exp Vector


@[path]
private lemma main
  [ExpPos α]
-- given
  (x : Tensor α s) :
-- imply
  exp x > 0 :=
-- proof
  GtExp_0 x.data

@[path]
private lemma ndarray
  [ExpPos α]
-- given
  (x : NDArray α s) :
-- imply
  exp x > 0 := by
-- proof
  intro i
  simp [Exp.exp]
  exact Real.GtExp_0 (x.data i)


-- created on 2026-07-27
-- updated on 2026-12-08
