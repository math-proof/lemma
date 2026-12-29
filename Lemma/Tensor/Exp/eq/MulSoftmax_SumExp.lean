import Lemma.Tensor.Exp.eq.MulSoftmax_KeepdimSumExp
import Lemma.Tensor.Mul_Keepdim.eq.Mul
open Exp Tensor


@[path]
private lemma main
  [ExpPos α]
  [IsOrderedCancelAddMonoid α]
-- given
  (X : Tensor α [n]) :
-- imply
  exp X = X.softmax * id (α := Tensor α []) (exp X).sum := by
-- proof
  conv_lhs => rw [Exp.eq.MulSoftmax_KeepdimSumExp X 0]
  simp [Mul_Keepdim.eq.Mul]
  rfl

@[path]
private lemma ndarray
  [ExpPos α]
  [IsOrderedCancelAddMonoid α]
-- given
  (X : NDArray α [n]) :
-- imply
  exp X = X.softmax * id (α := NDArray α []) (exp X).sum := by
-- proof
  conv_lhs => rw [Exp.eq.MulSoftmax_KeepdimSumExp.ndarray X 0]
  simp [Mul_Keepdim.eq.Mul.ndarray]
  rfl


-- created on 2021-12-14
-- updated on 2026-12-29
