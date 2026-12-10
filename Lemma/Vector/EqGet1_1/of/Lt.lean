import Lemma.List.EqGet__1
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
open Vector


@[path, fin, subst 1]
private lemma main
  [One α]
-- given
  (h_i : i < n) :
-- imply
  (1 : List.Vector α n)[i] = 1 :=
-- proof
  List.EqGet__1 ⟨i, h_i⟩

@[path, subst 1]
private lemma Fun
  [One α]
-- given
  (h_i : i < n) :
-- imply
  (1 : Fin n → α)[i] = 1 := by
-- proof
  simp


-- created on 2025-09-23
-- updated on 2026-12-09
