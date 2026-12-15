import Lemma.Vector.SEq.SEq.SEq.SEqBFnS
import Instance.Data.Tensor.Defs.Part2
open Bool Vector


@[path]
private lemma main
  [Div α]
  {A B : Tensor α s}
  {A' B' : Tensor α s'}
-- given
  (h_A : A ≃ A')
  (h_B : B ≃ B') :
-- imply
  A / B ≃ A' / B' :=
-- proof
  SEq.SEq.SEq.SEqBFnS h_A h_B (· / ·)

@[path]
private lemma ndarray
  [Div α]
  {A B : NDArray α s}
  {A' B' : NDArray α s'}
-- given
  (h_A : SEq (Vector := fun k => Fin k → α) A.data A'.data)
  (h_B : SEq (Vector := fun k => Fin k → α) B.data B'.data) :
-- imply
  SEq (Vector := fun k => Fin k → α) (A / B).data (A' / B').data := by
-- proof
  change Function.SEq (A.data / B.data) (A'.data / B'.data)
  exact SEq.SEq.SEq.SEqBFnS h_A h_B (· / ·)


-- created on 2026-08-15
-- updated on 2026-12-15
