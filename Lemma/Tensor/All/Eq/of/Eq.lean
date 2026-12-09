import Lemma.Tensor.Eq.is.All_EqGetS
open Tensor


@[path]
private lemma main
  {A B : Tensor α (n :: s)}
-- given
  (h : A = B) :
-- imply
  ∀ i : Fin n, A[i] = B[i] :=
-- proof
  All_EqGetS.of.Eq h


-- created on 2023-03-18
-- updated on 2026-12-09
