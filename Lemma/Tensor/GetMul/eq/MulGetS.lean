import Lemma.Tensor.Eq_Stack
import Lemma.Tensor.MulStackS.eq.Stack_Mul
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetMul.eq.MulGetS)
- [fin](?lemma=Tensor.GetMul.eq.MulGetS.fin)
-/
@[path, fin]
private lemma main
  [Mul α]
-- given
  (A B : Tensor α (n :: s))
  (i : Fin n) :
-- imply
  (A * B)[i] = A[i] * B[i] := by
-- proof
  conv in (A * B)[i] =>
    rw [Eq_Stack A]
    rw [Eq_Stack B]
  erw [MulStackS.eq.Stack_Mul]
  conv_lhs => erw [EqGetStack fun i : Fin n => A[i] * B[i]]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (A B : NDArray α (n :: s))
  (i : Fin n) :
-- imply
  (A * B)[i] = A[i] * B[i] :=
-- proof
  rfl


-- created on 2025-07-13
-- updated on 2026-12-20
