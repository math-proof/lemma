import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Lemma.Finset.All_EqCastCongrArg_NeEmptyAllSEqOf.All_Simeq.Ne
import Lemma.Finset.NeUnivEmpty
open Finset


@[path]
private lemma main
  [AddCommMonoid α]
  {x : Fin m → List.Vector α n}
  {y : Fin m → List.Vector α n'}
-- given
  (h : ∀ i : Fin m, x[i] ≃ y[i]) :
-- imply
  ∀ i : Fin m, cast (congrArg (List.Vector α) (h i).left) x[i] = y[i] := by
-- proof
  intro i
  apply All_EqCastCongrArg_NeEmptyAllSEqOf.All_Simeq.Ne (s := Finset.univ)
  ·
    apply NeUnivEmpty i
  ·
    aesop
  ·
    aesop


-- created on 2025-11-05
-- updated on 2025-11-06
