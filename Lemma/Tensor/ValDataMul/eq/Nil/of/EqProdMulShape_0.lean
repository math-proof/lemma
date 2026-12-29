import Lemma.Vector.ValCast.eq.Val.of.Eq
open Tensor Vector


@[path]
private lemma main
  [Mul α]
-- given
  (A : Tensor α s)
  (B : Tensor α s')
  (h : (List.mul_shape s s').prod = 0) :
-- imply
  (A.mul B).data.val = [] := by
-- proof
  unfold Tensor.mul
  rw [dite_eq_left h]
  exact ValCast.eq.Val.of.Eq h.symm List.Vector.nil

@[path]
private lemma ndarray
  [Mul α]
-- given
  (A : NDArray α s)
  (B : NDArray α s')
  (h : (List.mul_shape s s').prod = 0) :
-- imply
  (A.mul B).data =
    cast (congrArg (fun n => Fin n → α) h.symm) (fun i : Fin 0 => i.elim0) := by
-- proof
  funext i
  unfold NDArray.mul
  dsimp only
  rw [dite_eq_left h]
  exact Fin.elim0 (Fin.cast h i)


-- created on 2026-10-07
-- updated on 2026-12-11
