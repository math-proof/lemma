import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.MapCast.as.MapBFn.of.Eq
open Tensor


@[path]
private lemma main
  [Mul α]
-- given
  (h : s = s')
  (X : Tensor α s)
  (n : Tensor α []) :
-- imply
  have h := congrArg (Tensor α) h
  cast h (X * n) = cast h X * n :=
-- proof
  Cast_MapBFn.eq.MapCast.of.Eq h X n

@[path]
private lemma ndarray
  [Mul α]
-- given
  (h : s = s')
  (X : NDArray α s)
  (n : NDArray α []) :
-- imply
  have h := congrArg (NDArray α) h
  cast h (X * n) = cast h X * n := by
-- proof
  subst s'
  rfl


-- created on 2026-08-15
-- updated on 2026-12-12
