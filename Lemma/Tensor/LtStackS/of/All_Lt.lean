import Lemma.Tensor.BFnStackS.of.All_BFn.All_Iff_All_BFnGetSData
import Lemma.Tensor.Lt.is.LtDataS
open Tensor


@[path]
private lemma main
  [Preorder α]
  {X Y : Fin n → Tensor α s}
-- given
  (h : ∀ i : Fin n, X[i] < Y[i]) :
-- imply
  [i < n] X[i] < [i < n] Y[i] :=
-- proof
  BFnStackS.of.All_BFn.All_Iff_All_BFnGetSData (R := LT.lt) (R₀ := LT.lt) Lt.is.LtDataS h

@[path]
private lemma ndarray
  [Preorder α]
  {X Y : Fin n → NDArray α s}
-- given
  (h : ∀ i : Fin n, X[i] < Y[i]) :
-- imply
  [i : n] X[i] < [i : n] Y[i] :=
-- proof
  BFnStackS.of.All_BFn.All_Iff_All_BFnGetSData.ndarray
    (R := LT.lt) (R₀ := LT.lt) Lt.is.LtDataS.ndarray h


-- created on 2026-07-27
-- updated on 2026-12-15
