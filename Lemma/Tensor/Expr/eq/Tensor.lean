import Lemma.Tensor.Eq_Stack
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α [4, 3]) :
-- imply
  X = [i < 4] [j < 3] X[i][j] := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  exact (Eq_Stack X[i]).trans (EqGetStack (f := fun k : Fin 4 => [j < 3] X[k][j]) i).symm

@[path]
private lemma ndarray
-- given
  (X : NDArray α [4, 3]) :
-- imply
  X = [i : 4] [j : 3] X[i][j] := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  exact (Eq_Stack.ndarray X[i]).trans (EqGetStack.ndarray (f := fun k : Fin 4 => [j : 3] X[k][j]) i).symm


-- created on 2022-01-12
-- updated on 2026-12-20
