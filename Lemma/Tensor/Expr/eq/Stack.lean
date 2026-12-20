import Lemma.Tensor.Eq_Stack
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α (n :: s)) :
-- imply
  X = [i < n] X[i] :=
-- proof
  Eq_Stack X

@[path]
private lemma ndarray
-- given
  (X : NDArray α (n :: s)) :
-- imply
  X = [i : n] X[i] :=
-- proof
  Eq_Stack.ndarray X


-- created on 2019-05-08
-- updated on 2026-12-20
