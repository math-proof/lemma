import Lemma.Vector.EqUnflatten.is.Eq_Flatten
import Lemma.Vector.FlattenReplicateReplicate.eq.Replicate
open Vector


@[path]
private lemma main
-- given
  (m n : ℕ)
  (x : α) :
-- imply
  (List.Vector.replicate (m * n) x).unflatten = List.Vector.replicate m (List.Vector.replicate n x) := by
-- proof
  apply EqUnflatten.of.Eq_Flatten
  rw [FlattenReplicateReplicate.eq.Replicate]

/-- The function view of `ReplicateReplicate`: unflattening a constant function is a replicate of replicates. -/
@[path]
private lemma Fun
-- given
  (m n : ℕ)
  (x : α) :
-- imply
  Function.unflatten (Function.replicate (m * n) x) = Function.replicate m (Function.replicate n x) := by
-- proof
  funext i j
  simp [Function.unflatten, Function.replicate]


-- created on 2025-11-30
-- updated on 2026-11-30
