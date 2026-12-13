import Lemma.Tensor.SEqToVectorS.of.SEq
open Tensor Bool


@[path]
private lemma main
-- given
  (h : n = n')
  (X : Tensor α (n :: s)) :
-- imply
  (cast (congrArg (Tensor α) (congrArg s.cons h)) X).toVector ≃ X.toVector := by
-- proof
  apply SEqToVectorS.of.SEq
  apply SEqCast.of.SEq.Eq
  ·
    simpa
  ·
    rfl

@[path]
private lemma ndarray
-- given
  (h : n = n')
  (X : NDArray α (n :: s)) :
-- imply
  SEq (Vector := fun k => Fin k → NDArray α s)
    (cast (congrArg (NDArray α) (congrArg s.cons h)) X).toVector X.toVector := by
-- proof
  apply SEqToVectorS.of.SEq.ndarray
  apply SEqCast.of.SEq.Eq
  ·
    simpa
  ·
    rfl


-- created on 2026-01-11
-- updated on 2026-12-14
