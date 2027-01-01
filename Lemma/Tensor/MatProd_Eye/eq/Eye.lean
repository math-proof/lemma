import Lemma.Tensor.EqDotEye
import Lemma.Tensor.MatProd.eq.DotMatProd
import Def.Tensor.Tensor.Nat
open Tensor


@[path]
private lemma main
  [Semiring α] [CharZero α]
-- given
  (n m : ℕ) :
-- imply
  (Function.matProd (n := m) (α := α) (m := n) (fun _ => eye (α := α) m) : Tensor α [m, m]) = eye m := by
-- proof
  induction n with
  | zero => exact MatProd.eq.DotMatProd.zero (fun _ => eye m)
  | succ n ih =>
    refine (MatProd.eq.DotMatProd (n := n) (f := fun _ => eye m)).trans ?_
    refine Eq.trans (congrArg (fun X : Tensor α [m, m] => X ⬝ eye (α := α) m) ih) ?_
    exact EqDotEye _

@[path]
private lemma ndarray
  [Semiring α] [CharZero α]
-- given
  (n m : ℕ) :
-- imply
  (Function.matProd (n := m) (α := α) (m := n) (fun _ => NDArray.eye (α := α) m) : NDArray α [m, m]) = NDArray.eye m := by
-- proof
  induction n with
  | zero => exact MatProd.eq.DotMatProd.zero_nd (fun _ => NDArray.eye m)
  | succ n ih =>
    refine (MatProd.eq.DotMatProd.ndarray (n := n) (f := fun _ => NDArray.eye m)).trans ?_
    refine Eq.trans (congrArg (fun X : NDArray α [m, m] => X ⬝ NDArray.eye (α := α) m) ih) ?_
    exact EqDotEye.ndarray _


-- created on 2026-09-10
-- updated on 2026-12-30
