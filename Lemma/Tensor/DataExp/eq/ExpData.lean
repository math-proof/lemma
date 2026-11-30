import Instance.Data.Tensor.Exp
open Exp


@[path]
private lemma main
  [Exp α]
-- given
  (X : Tensor α s) :
-- imply
  (exp X).data = exp X.data :=
-- proof
  rfl

@[path]
private lemma ndarray
  [Exp α]
-- given
  (X : NDArray α s) :
-- imply
  (exp X).data = exp X.data :=
-- proof
  rfl


-- created on 2025-10-11
-- updated on 2026-11-29
