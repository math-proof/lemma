import Lemma.Finset.NeUniv.Gt_0
import Lemma.Finset.Lt0Sum.All_Gt_0.Ne
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open Finset


@[path]
private lemma main
  [AddCommMonoid N] [PartialOrder N] [IsOrderedCancelAddMonoid N]
  {x : Fin n → N}
-- given
  (h_n : n > 0)
  (h : ∀ i : Fin n, x[i] > 0) :
-- imply
  ∑ i : Fin n, x[i] > 0 := by
-- proof
  apply Lt0Sum.All_Gt_0.Ne (s := Finset.univ)
  ·
    apply NeUniv.Gt_0 h_n
  ·
    intro i _
    exact h i


-- created on 2025-12-04
-- updated on 2026-12-20
