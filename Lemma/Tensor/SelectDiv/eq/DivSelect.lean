import Lemma.Tensor.SelectBFn.eq.BFnSelect
open Tensor


@[path]
private lemma main
  [Div α]
  {d : Fin s.length}
-- given
  (X : Tensor α s)
  (B : Tensor α [])
  (i : Fin s[d]) :
-- imply
  (X / B).select d i = X.select d i / B :=
-- proof
  SelectBFn.eq.BFnSelect (· / ·) X B i

@[path]
private lemma ndarray
  [Div α]
  {d : Fin s.length}
-- given
  (X : NDArray α s)
  (B : NDArray α [])
  (i : Fin s[d]) :
-- imply
  (X / B).select d i = X.select d i / B :=
-- proof
  SelectBFn.eq.BFnSelect.ndarray (· / ·) X B i


-- created on 2026-08-12
-- updated on 2026-12-14
