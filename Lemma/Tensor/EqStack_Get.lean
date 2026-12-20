import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.EqStack_Get)
- [fin](?lemma=Tensor.EqStack_Get.fin)
-/
@[path, fin]
private lemma main
-- given
  (X : Tensor α (n :: s)) :
-- imply
  [i < n] X[i] = X := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  exact EqGetStack (f := fun k : Fin n => X[k]) i

@[path]
private lemma ndarray
-- given
  (X : NDArray α (n :: s)) :
-- imply
  [i : n] X[i] = X := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  exact EqGetStack.ndarray (f := fun k : Fin n => X[k]) i


-- created on 2025-11-11
-- updated on 2026-12-20
