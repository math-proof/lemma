import Lemma.Tensor.BFnStackS.of.All_BFn.All_Iff_All_BFnGetSData
import Lemma.Tensor.Le.is.LeDataS
open Tensor


@[path]
private lemma main
  [LE α]
  {X Y : Fin n → Tensor α s}
-- given
  (h : ∀ i : Fin n, X[i] ≤ Y[i]) :
-- imply
  [i < n] X[i] ≤ [i < n] Y[i] :=
-- proof
  BFnStackS.of.All_BFn.All_Iff_All_BFnGetSData (R := LE.le) (R₀ := LE.le) Le.is.LeDataS h

@[path]
private lemma ndarray
  [LE α]
  {X Y : Fin n → NDArray α s}
-- given
  (h : ∀ i : Fin n, X[i] ≤ Y[i]) :
-- imply
  [i : n] X[i] ≤ [i : n] Y[i] :=
-- proof
  BFnStackS.of.All_BFn.All_Iff_All_BFnGetSData.ndarray
    (R := LE.le) (R₀ := LE.le) Le.is.LeDataS.ndarray h


-- created on 2026-07-27
-- updated on 2026-12-15
