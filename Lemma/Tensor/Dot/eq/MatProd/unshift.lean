import Lemma.Tensor.DotDot.eq.Dot_Dot
import Lemma.Tensor.EqDotEye
import Lemma.Tensor.EqDot_Eye
import Lemma.Tensor.MatProd.eq.DotMatProd
open Tensor


@[path]
private lemma main
  [Semiring α] [CharZero α]
  {m : ℕ}
-- given
  (f : Fin n.succ → Tensor α [m, m]) :
-- imply
  f[0] ⬝ (Function.matProd (n := m) (α := α) (m := n) (fun i => f[i.succ]) : Tensor α [m, m]) =
    (Function.matProd (n := m) (α := α) (m := n.succ) (fun i => f[i]) : Tensor α [m, m]) := by
-- proof
  induction n with
  | zero =>
    refine Eq.trans ?_ (DotMatProd.eq.MatProd (f := f))
    refine Eq.trans (congrArg (fun X : Tensor α [m, m] => f[0] ⬝ X)
      (MatProd.eq.DotMatProd.zero (fun i => f[i.succ]))) ?_
    refine Eq.trans ((EqDot_Eye f[0]).trans (EqDotEye f[0]).symm) ?_
    exact congrArg (fun X : Tensor α [m, m] => X ⬝ f[0])
      (MatProd.eq.DotMatProd.zero (fun i => f[i.castSucc])).symm
  | succ n ih =>
    let a := f[(Fin.last n).succ]
    refine Eq.trans (congrArg (fun X : Tensor α [m, m] => f[0] ⬝ X)
      (MatProd.eq.DotMatProd (n := n) (f := fun j => f[j.succ]))) ?_
    refine Eq.trans (DotDot.eq.Dot_Dot (l := m) (m := m) (n := m) (o := m)
      (L := f[0]) (M := (Function.matProd (n := m) (α := α) (m := n) (fun i => f[i.castSucc.succ]) : Tensor α [m, m])) (N := a)).symm ?_
    refine Eq.trans (congrArg (fun X : Tensor α [m, m] => X ⬝ a) (ih (fun i => f[i.castSucc]))) ?_
    exact DotMatProd.eq.MatProd (f := f)

@[path]
private lemma ndarray
  [Semiring α] [CharZero α]
  {m : ℕ}
-- given
  (f : Fin n.succ → NDArray α [m, m]) :
-- imply
  f[0] ⬝ (Function.matProd (n := m) (α := α) (m := n) (fun i => f[i.succ]) : NDArray α [m, m]) =
    (Function.matProd (n := m) (α := α) (m := n.succ) (fun i => f[i]) : NDArray α [m, m]) := by
-- proof
  induction n with
  | zero =>
    refine Eq.trans ?_ (DotMatProd.eq.MatProd.ndarray (f := f))
    refine Eq.trans (congrArg (fun X : NDArray α [m, m] => f[0] ⬝ X)
      (MatProd.eq.DotMatProd.zero_nd (fun i => f[i.succ]))) ?_
    refine Eq.trans ((EqDot_Eye.ndarray f[0]).trans (EqDotEye.ndarray f[0]).symm) ?_
    exact congrArg (fun X : NDArray α [m, m] => X ⬝ f[0])
      (MatProd.eq.DotMatProd.zero_nd (fun i => f[i.castSucc])).symm
  | succ n ih =>
    let a := f[(Fin.last n).succ]
    refine Eq.trans (congrArg (fun X : NDArray α [m, m] => f[0] ⬝ X)
      (MatProd.eq.DotMatProd.ndarray (n := n) (f := fun j => f[j.succ]))) ?_
    refine Eq.trans (DotDot.eq.Dot_Dot.ndarray (l := m) (m := m) (n := m) (o := m)
      (L := f[0]) (M := (Function.matProd (n := m) (α := α) (m := n) (fun i => f[i.castSucc.succ]) : NDArray α [m, m])) (N := a)).symm ?_
    refine Eq.trans (congrArg (fun X : NDArray α [m, m] => X ⬝ a) (ih (fun i => f[i.castSucc]))) ?_
    exact DotMatProd.eq.MatProd.ndarray (f := f)


-- created on 2021-12-13
-- updated on 2026-12-29
