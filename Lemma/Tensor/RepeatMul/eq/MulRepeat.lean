import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.RepeatBFn.eq.BFnRepeat
open Tensor


@[path]
private lemma main
  [Mul α]
-- given
  (X : Tensor α s)
  (B : Tensor α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X * B).repeat d n = X.repeat d n * B :=
-- proof
  RepeatBFn.eq.BFnRepeat (f := (· * · : α → α → α)) X B d n

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X : NDArray α s)
  (B : NDArray α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X * B).repeat d n = X.repeat d n * B :=
-- proof
  RepeatBFn.eq.BFnRepeat.ndarray (f := (· * · : α → α → α)) X B d n


-- created on 2026-08-15
-- updated on 2026-12-15
