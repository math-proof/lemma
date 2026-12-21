import Lemma.Finset.Sum.of.All_Eq
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open Finset


@[path]
private lemma main
  [AddCommMonoid β]
  {x y : Fin n → β}
-- given
  (h : ∀ i : Fin n, x[i] = y[i]) :
-- imply
  ∑ i : Fin n, x[i] = ∑ i : Fin n, y[i] := by
-- proof
  apply Sum.of.All_Eq
  intro i _
  exact h i


-- created on 2018-02-19
-- updated on 2026-12-21
