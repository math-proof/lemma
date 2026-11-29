import Lemma.Real.EqLogExp
import Lemma.Vector.GetExp.eq.ExpGet
import Lemma.Vector.GetLog.eq.LogGet
open Exp Log Vector


@[path]
private lemma main
  [LogPos α]
-- given
  (x : List.Vector α n) :
-- imply
  log (exp x) = x := by
-- proof
  ext i
  rw [GetLog.eq.LogGet.fin]
  rw [GetExp.eq.ExpGet.fin]
  apply Real.EqLogExp


-- created on 2025-12-04
