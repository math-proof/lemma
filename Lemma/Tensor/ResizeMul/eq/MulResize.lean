import Lemma.Tensor.ResizeBFn.eq.BFnResize
open Tensor


@[path]
private lemma main
  [MulZeroClass α]
-- given
  (X : Tensor α s)
  (B : Tensor α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X * B).resize d n = X.resize d n * B :=
-- proof
  ResizeBFn.eq.BFnResize (zero_mul ·) X B d n

@[path]
private lemma ndarray
  [MulZeroClass α]
-- given
  (X : NDArray α s)
  (B : NDArray α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X * B).resize d n = X.resize d n * B :=
-- proof
  ResizeBFn.eq.BFnResize.ndarray (zero_mul ·) X B d n


-- created on 2026-08-15
-- updated on 2026-12-13
