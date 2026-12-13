import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.DataLog.eq.LogData
import Lemma.Vector.EqLogExp
open Exp Log Vector Tensor


@[path]
private lemma main
  [LogPos α]
-- given
  (X : Tensor α s) :
-- imply
  log (exp X) = X := by
-- proof
  apply Eq.of.EqDataS
  rw [DataLog.eq.LogData]
  rw [DataExp.eq.ExpData]
  apply EqLogExp

@[path]
private lemma ndarray
  [LogPos α]
-- given
  (X : NDArray α s) :
-- imply
  log (exp X) = X := by
-- proof
  apply ndarray_data_injective
  rw [DataLog.eq.LogData.ndarray]
  rw [DataExp.eq.ExpData.ndarray]
  funext i
  exact Real.EqLogExp (X.data i)


-- created on 2025-12-04
-- updated on 2026-12-13
