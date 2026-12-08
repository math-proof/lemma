import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector
import Notation.Data.Vector.Cons


@[path]
private lemma main
-- given
  (h : i < m)
  (head : List.Vector α n)
  (tail : List.Vector (List.Vector α n) m):
-- imply
  (head ::ᵥ tail)[i + 1] = tail[i] := by
-- proof
  simp [GetElem.getElem]
  simp [List.Vector.cons]
  let ⟨tail, _⟩ := tail
  simp [List.Vector.get]

@[path]
private lemma Fun
-- given
  (h : i < m)
  (head : Fin n → α)
  (tail : Fin m → Fin n → α):
-- imply
  (head ::ᵥ tail)[i + 1] = tail[i] := by
-- proof
  show Function.cons head tail ⟨i + 1, Nat.succ_lt_succ h⟩ = tail ⟨i, h⟩
  rfl


-- created on 2025-05-31
-- updated on 2026-11-29
