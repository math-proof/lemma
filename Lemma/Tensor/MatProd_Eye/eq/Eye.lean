import Notation.Infixr.Dot
import Lemma.Tensor.EqDotEye
import Lemma.Tensor.MatProd.eq.DotMatProd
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


-- created on 2026-09-10
-- updated on 2026-12-29
