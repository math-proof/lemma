import Lemma.Tensor.EqStack_Get
import Lemma.Tensor.Exp.eq.MulSoftmax_KeepdimSumExp
import Lemma.Tensor.MapStack.eq.Stack_Map
open Exp Tensor


@[path]
private lemma main
-- given
  (X : Tensor ℝ [m, n]) :
-- imply
  [i < m] exp X[i] = X.softmax * (exp X).sum.keepdim := by
-- proof
  refine Eq.trans ?_ (Exp.eq.MulSoftmax_KeepdimSumExp X 1)
  exact (Stack_Map.eq.MapStack (f := Exp.exp) (fun i : Fin m => X[i])).trans
    (congrArg (Tensor.map Exp.exp) (EqStack_Get X))

@[path]
private lemma ndarray
-- given
  (X : NDArray ℝ [m, n]) :
-- imply
  [i : m] exp X[i] = X.softmax * (exp X).sum.keepdim := by
-- proof
  refine Eq.trans ?_ (Exp.eq.MulSoftmax_KeepdimSumExp.ndarray X 1)
  exact (Stack_Map.eq.MapStack.ndarray (f := Exp.exp) (fun i : Fin m => X[i])).trans
    (congrArg (NDArray.map Exp.exp) (EqStack_Get.ndarray X))


-- created on 2022-01-10
-- updated on 2026-12-29
