import Lemma.Real.EqLogExp
import Lemma.Vector.GetExp.eq.ExpGet
import Lemma.Vector.GetLog.eq.LogGet
open Exp Log Vector Real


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

@[path]
private lemma Fun
  [LogPos α]
-- given
  (x : Fin n → α) :
-- imply
  log (exp x) = x := by
-- proof
  funext i
  exact Real.EqLogExp x[i]


-- created on 2025-12-04
-- updated on 2026-11-29
