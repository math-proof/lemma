import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Fin.Logarithm
import Instance.Data.Vector.Functions
open Log


/--
attribute generated:
- [path](?lemma=Vector.GetLog.eq.LogGet)
- [fin](?lemma=Vector.GetLog.eq.LogGet)
-/
@[path, fin]
private lemma main
  [Log α]
-- given
  (x : List.Vector α n)
  (i : Fin n) :
-- imply
  (log x)[i] = log x[i] := by
-- proof
  simp [Log.log]

@[path, Fun]
private lemma Fun
  [Log α]
-- given
  (x : Fin n → α)
  (i : Fin n) :
-- imply
  (log x)[i] = log x[i] := by
-- proof
  simp [Log.log]


-- created on 2025-12-04
-- updated on 2026-11-29
