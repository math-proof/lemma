import Lemma.Tensor.ResizeBFn.eq.BFnResize
open Tensor


@[path]
private lemma main
  [GroupWithZero α]
-- given
  (X : Tensor α s)
  (B : Tensor α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X / B).resize d n = X.resize d n / B :=
-- proof
  ResizeBFn.eq.BFnResize (zero_div ·) X B d n

@[path]
private lemma ndarray
  [GroupWithZero α]
-- given
  (X : NDArray α s)
  (B : NDArray α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X / B).resize d n = X.resize d n / B :=
-- proof
  ResizeBFn.eq.BFnResize.ndarray (zero_div ·) X B d n


-- created on 2026-08-12
-- updated on 2026-12-13
