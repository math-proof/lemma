import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.UnsqueezeBFn.eq.BFnUnsqueeze
open Tensor


@[path]
private lemma main
  [Mul α]
-- given
  (X : Tensor α s)
  (B : Tensor α [])
  (d : ℕ) :
-- imply
  (X * B).unsqueeze d = X.unsqueeze d * B :=
-- proof
  UnsqueezeBFn.eq.BFnUnsqueeze (f := (· * · : α → α → α)) X B d

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X : NDArray α s)
  (B : NDArray α [])
  (d : ℕ) :
-- imply
  (X * B).unsqueeze d = X.unsqueeze d * B :=
-- proof
  UnsqueezeBFn.eq.BFnUnsqueeze.ndarray (f := (· * · : α → α → α)) X B d


-- created on 2026-08-15
-- updated on 2026-12-20
