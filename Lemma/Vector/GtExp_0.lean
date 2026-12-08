import Instance.Data.Fin.Exp
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Functions
import Lemma.Real.GtExp_0
open Real Vector Exp


@[path]
private lemma main
  [ExpPos α]
-- given
  (x : List.Vector α n) :
-- imply
  exp x > 0 := by
-- proof
  intro i
  simp [Exp.exp, GetElem.getElem, EqGet0_0.fin]
  exact GtExp_0 x[i]

@[path, Fun]
private lemma Fun
  [ExpPos α]
-- given
  (x : Fin n → α) :
-- imply
  ∀ i, exp x i > 0 := by
-- proof
  intro i
  exact GtExp_0 x[i]


-- created on 2026-07-27
-- updated on 2026-11-29
