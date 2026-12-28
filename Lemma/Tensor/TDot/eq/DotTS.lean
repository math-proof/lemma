import Lemma.Tensor.Dot
import Lemma.Tensor.EqTT
import Lemma.Tensor.GetDot.eq.DotGetS
open Tensor


@[path]
private lemma main
  [CommMagma α] [Add α] [Zero α]
-- given
  (X : Tensor α [m, k])
  (Y : Tensor α [k, n]) :
-- imply
  (X ⬝ᵥ Y)ᵀ = Yᵀ ⬝ᵥ Xᵀ := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  apply Eq.of.All_EqGetS.fin
  intro j
  conv_lhs => erw [EqGetT.fin]
  conv_lhs => erw [GetDot.eq.DotGetS.fin]
  conv_rhs => erw [GetDot.eq.DotGetS.fin]
  conv_rhs =>
    arg 2
    erw [EqTT]
  apply Dot.comm

@[path]
private lemma ndarray
  [CommMagma α] [Add α] [Zero α]
-- given
  (X : NDArray α [m, k])
  (Y : NDArray α [k, n]) :
-- imply
  (X ⬝ᵥ Y).T = Y.T ⬝ᵥ X.T := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  conv_lhs => erw [EqGetT.ndarray]
  conv_lhs => erw [GetDot.eq.DotGetS.ndarray]
  conv_rhs => erw [GetDot.eq.DotGetS.ndarray]
  conv_rhs =>
    arg 2
    erw [EqTT.ndarray]
  apply Tensor.Dot.ndarray_Comm


-- created on 2026-07-21
-- updated on 2026-12-28
