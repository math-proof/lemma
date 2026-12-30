import Lemma.Tensor.EqDotEye
import Lemma.Tensor.MatProd.eq.DotMatProd
open Tensor


@[path]
private lemma main
  [Semiring α] [CharZero α]
  {m : ℕ}
-- given
  (a : Tensor α [m, m]) :
-- imply
  (Function.matProd (n := m) (α := α) (m := 1) (fun _ => a) : Tensor α [m, m]) = a := by
-- proof
  refine (MatProd.eq.DotMatProd (n := 0) (f := fun _ => a)).trans ?_
  refine Eq.trans (congrArg (fun X : Tensor α [m, m] => X ⬝ᵥ a) (MatProd.eq.DotMatProd.zero (fun _ => a))) ?_
  exact EqDotEye a

@[path]
private lemma ndarray
  [Semiring α] [CharZero α]
  {m : ℕ}
-- given
  (a : NDArray α [m, m]) :
-- imply
  (Function.matProd (n := m) (α := α) (m := 1) (fun _ => a) : NDArray α [m, m]) = a := by
-- proof
  refine (MatProd.eq.DotMatProd.ndarray (n := 0) (f := fun _ => a)).trans ?_
  refine Eq.trans (congrArg (fun X : NDArray α [m, m] => X ⬝ᵥ a) (MatProd.eq.DotMatProd.zero_nd (fun _ => a))) ?_
  exact EqDotEye.ndarray a


-- created on 2026-09-10
-- updated on 2026-12-30
