import Lemma.Tensor.EqGetT
open Tensor


@[path]
private lemma main
-- given
  (X : Tensor α [m, n]) :
-- imply
  Xᵀᵀ = X := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  apply Eq.of.All_EqGetS.fin
  intro j
  conv_lhs => erw [EqGetT.fin]
  conv_lhs => erw [EqGetT.fin]
  rfl

@[path]
private lemma ndarray
-- given
  (X : NDArray α [m, n]) :
-- imply
  X.T.T = X := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  conv_lhs => erw [EqGetT.ndarray]
  conv_lhs => erw [EqGetT.ndarray]
  rfl


-- created on 2026-07-21
-- updated on 2026-12-22
