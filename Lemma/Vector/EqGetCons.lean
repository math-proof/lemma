import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Notation.Data.Vector.Cons


@[path]
private lemma main
-- given
  (head : List.Vector α n)
  (tail : List.Vector (List.Vector α n) m) :
-- imply
  (head ::ᵥ tail)[0] = head := by
-- proof
  simp [GetElem.getElem]

@[path]
private lemma Fun
-- given
  (head : Fin n → α)
  (tail : Fin m → Fin n → α) :
-- imply
  (head ::ᵥ tail)[0] = head := by
-- proof
  simp


-- created on 2025-05-08
-- updated on 2026-11-29
