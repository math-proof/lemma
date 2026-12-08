import Instance.Data.Vector.Vector
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin


@[path]
private lemma main
  [Inhabited α]
  {i : Fin n}
  {v : List.Vector α n}
-- given
  (h : v = default) :
-- imply
  v[i] = default := by
-- proof
  rw [h]
  simp [Inhabited.default]
  simp [GetElem.getElem]

@[path]
private lemma Fun
  [Inhabited α]
  {i : Fin n}
  {v : Fin n → α}
-- given
  (h : v = default) :
-- imply
  v[i] = default := by
-- proof
  rw [h]
  simp


-- created on 2025-05-09
-- updated on 2026-11-29
