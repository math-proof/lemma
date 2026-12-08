import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin


@[path]
private lemma main
-- given
  (v : List.Vector α n)
  (i : Fin n) :
-- imply
  v.get i = v[i] := by
-- proof
  simp [GetElem.getElem]

@[path]
private lemma Fun
-- given
  (v : Fin n → α)
  (i : Fin n) :
-- imply
  v i = v[i] := by
-- proof
  rfl


-- created on 2025-07-12
-- updated on 2026-11-29
