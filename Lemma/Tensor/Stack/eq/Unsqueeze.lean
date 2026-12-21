import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.EqGetUnsqueeze_0
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α s) :
-- imply
  [_ < 1] X = X.unsqueeze 0 := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  fin_cases i
  erw [EqGetUnsqueeze_0.fin]
  rw [EqGetStack.fin (f := fun _ : Fin 1 => X)]

@[path]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  [_ : 1] X = X.unsqueeze 0 := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  fin_cases i
  erw [EqGetUnsqueeze_0.ndarray]
  exact EqGetStack.ndarray (fun _ : Fin 1 => X) ⟨0, by omega⟩


-- created on 2026-07-22
-- updated on 2026-12-21
