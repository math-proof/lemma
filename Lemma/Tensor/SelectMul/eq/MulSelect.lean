import Lemma.Tensor.SelectBFn.eq.BFnSelect
open Tensor


@[path]
private lemma main
  [Mul α]
  {d : Fin s.length}
-- given
  (X : Tensor α s)
  (B : Tensor α [])
  (i : Fin s[d]) :
-- imply
  (X * B).select d i = X.select d i * B :=
-- proof
  SelectBFn.eq.BFnSelect (f := (· * · : α → α → α)) X B i

@[path]
private lemma ndarray
  [Mul α]
  {d : Fin s.length}
-- given
  (X : NDArray α s)
  (B : NDArray α [])
  (i : Fin s[d]) :
-- imply
  (X * B).select d i = X.select d i * B :=
-- proof
  SelectBFn.eq.BFnSelect.ndarray (f := (· * · : α → α → α)) X B i


-- created on 2026-08-15
-- updated on 2026-12-14
