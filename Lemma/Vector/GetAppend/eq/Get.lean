import Mathlib.Data.Fin.Tuple.Basic
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Vector.ValAppend.eq.AppendValS
open Vector


@[path]
private lemma main
-- given
  (a : List.Vector α n)
  (b : List.Vector α m)
  (i : Fin n) :
-- imply
  (a ++ b)[i] = a[i] := by
-- proof
  simp [GetElem.getElem]
  simp [List.Vector.get]
  simp [ValAppend.eq.AppendValS]

@[path]
private lemma Fun
-- given
  (a : Fin n → α)
  (b : Fin m → α)
  (i : Fin n) :
-- imply
  (a ++ b)[i] = a[i] := by
-- proof
  show Fin.append a b ⟨i.val, by omega⟩ = a[i]
  simp [Fin.append, Fin.addCases, i.isLt]


-- created on 2025-05-30
-- updated on 2026-11-29
