import Lemma.Bool.EqCast.of.SEq
import Lemma.Tensor.SEqRepeat.of.EqMul_Get
open Tensor Bool


@[path]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (h : n * s[d] = s[d])
  (X : Tensor α s) :
-- imply
  X.repeat d n = cast (by simp_all) X := by
-- proof
  apply Eq_Cast.of.SEq
  apply SEqRepeat.of.EqMul_Get h

@[path]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (h : n * s[d] = s[d])
  (X : NDArray α s) :
-- imply
  X.repeat d n = cast (by simp_all) X := by
-- proof
  apply Eq_Cast.of.SEq
  apply SEqRepeat.of.EqMul_Get.ndarray h


-- created on 2026-01-13
-- updated on 2026-12-20
