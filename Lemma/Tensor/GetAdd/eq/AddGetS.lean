import Lemma.Tensor.Eq_Stack
import Lemma.Tensor.AddStackS.eq.Stack_Add
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetAdd.eq.AddGetS)
- [fin](?lemma=Tensor.GetAdd.eq.AddGetS.fin)
-/
@[path, fin]
private lemma main
  [Add α]
-- given
  (A B : Tensor α (m :: s))
  (i : Fin m) :
-- imply
  (A + B)[i] = A[i] + B[i] := by
-- proof
  conv in (A + B)[i] =>
    rw [Eq_Stack A]
    rw [Eq_Stack B]
  erw [AddStackS.eq.Stack_Add]
  have := EqGetStack fun i : Fin m => A[i] + B[i]
  erw [this]

@[path]
private lemma ndarray
  [Add α]
-- given
  (A B : NDArray α (m :: s))
  (i : Fin m) :
-- imply
  (A + B)[i] = A[i] + B[i] :=
-- proof
  rfl


-- created on 2025-07-20
-- updated on 2026-12-20
