import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α (s₀ :: s)) :
-- imply
  X = [i < s₀] X[i] := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  rw [← EqGetStack (fun i : Fin s₀ => X[i])]
  rfl

@[path]
private lemma ndarray
-- given
  (X : NDArray α (s₀ :: s)) :
-- imply
  X = [i : s₀] X[i] := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  exact (EqGetStack.ndarray (f := fun k : Fin s₀ => X[k]) i).symm


-- created on 2025-07-02
-- updated on 2026-12-20
