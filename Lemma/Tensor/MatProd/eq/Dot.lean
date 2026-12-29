import Lemma.Tensor.EqDotEye
import Lemma.Tensor.MatProd.eq.DotMatProd
import Notation.Infixr.Dot
import Instance.Data.Vector.Basic.Dot
open Tensor


@[path]
private lemma main
  [Semiring α] [CharZero α]
  {m : ℕ}
-- given
  (f : Fin 2 → Tensor α [m, m]) :
-- imply
  (Function.matProd (n := m) (α := α) (m := 2) (fun i => f[i]) : Tensor α [m, m]) = f[0] ⬝ f[1] := by
-- proof
  refine (MatProd.eq.DotMatProd (n := 1) (f := f)).trans ?_
  refine congrArg (fun X : Tensor α [m, m] => X ⬝ f[1]) ?_
  refine (MatProd.eq.DotMatProd (n := 0) (f := fun i => f[i.castSucc])).trans ?_
  refine Eq.trans (congrArg (fun X : Tensor α [m, m] => X ⬝ f[0])
    (MatProd.eq.DotMatProd.zero (fun i => f[i.castSucc.castSucc]))) ?_
  exact EqDotEye f[0]


-- created on 2020-11-16
-- updated on 2026-12-29
