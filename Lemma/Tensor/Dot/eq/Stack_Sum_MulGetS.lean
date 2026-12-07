import Lemma.Tensor.GetDot.eq.Sum_MulGetS
import Instance.Data.Vector.Basic.Dot
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Dot.eq.Stack_Sum_MulGetS)
- [fin](?lemma=Tensor.Dot.eq.Stack_Sum_MulGetS.fin)
- [comm](?lemma=Tensor.Stack_Sum_MulGetS.eq.Dot)
- [fin.comm](?lemma=Tensor.Stack_Sum_MulGetS.eq.Dot.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [m, l])
  (B : Tensor α [l, n]) :
-- imply
  A ⬝ᵥ B = [i < m] [j < n] ∑ k : Fin l, id (α := Tensor α []) A[i][k] * id (α := Tensor α []) B[k][j] := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  apply Eq.of.All_EqGetS.fin
  intro j
  conv_rhs => erw [EqGetStack.fin (i := i)]
  conv_rhs => erw [EqGetStack.fin (i := j)]
  simp [GetElem.getElem]
  apply GetDot.eq.Sum_MulGetS.fin


@[path, fin, comm, fin.comm]
private lemma vm
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [l])
  (B : Tensor α [l, n]) :
-- imply
  A ⬝ᵥ B = [j < n] ∑ k : Fin l, id (α := Tensor α []) A[k] * id (α := Tensor α []) B[k][j] := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro j
  conv_rhs => erw [EqGetStack.fin (i := j)]
  simp [GetElem.getElem]
  apply GetDot.eq.Sum_MulGetS.une.fin


/--
Matrix–vector product as a stack of inner products.
-/
@[path, fin, comm, fin.comm]
private lemma mv
  [Mul α] [AddCommMonoid α]
-- given
  (A : Tensor α [n, k])
  (C : Tensor α [k]) :
-- imply
  A ⬝ᵥ C = [i < n] ∑ p : Fin k, id (α := Tensor α []) A[i][p] * id (α := Tensor α []) C[p] := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  conv_rhs => erw [EqGetStack.fin (i := i)]
  apply GetDot.eq.Sum_MulGetS.mv.fin


-- created on 2018-04-02
-- updated on 2026-08-24
