import Lemma.Tensor.Eq.is.All_EqGetS
open Tensor


@[path]
private lemma main
  {A B : Tensor α (n :: s)}
-- given
  (h : A ≠ B) :
-- imply
  ∃ i : Fin n, A[i] ≠ B[i] :=
-- proof
  not_forall.mp (fun h' => h (Eq.of.All_EqGetS h'))

@[path]
private lemma ndarray
  {A B : NDArray α (n :: s)}
-- given
  (h : A ≠ B) :
-- imply
  ∃ i : Fin n, A[i] ≠ B[i] :=
-- proof
  not_forall.mp (fun h' => h (Eq.of.All_EqGetS.ndarray h'))


-- created on 2023-05-01
-- updated on 2026-12-29
