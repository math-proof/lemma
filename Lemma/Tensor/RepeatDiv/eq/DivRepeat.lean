import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.RepeatBFn.eq.BFnRepeat
open Tensor


@[path]
private lemma main
  [Div α]
-- given
  (X : Tensor α s)
  (B : Tensor α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X / B).repeat d n = X.repeat d n / B :=
-- proof
  RepeatBFn.eq.BFnRepeat (· / ·) X B d n

@[path]
private lemma ndarray
  [Div α]
-- given
  (X : NDArray α s)
  (B : NDArray α [])
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X / B).repeat d n = X.repeat d n / B :=
-- proof
  RepeatBFn.eq.BFnRepeat.ndarray (· / ·) X B d n


-- created on 2026-08-12
-- updated on 2026-12-15
