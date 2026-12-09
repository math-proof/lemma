import Lemma.Vector.UnflattenReplicate.eq.ReplicateReplicate
open Vector


/--
attribute generated:
- [path](?lemma=Vector.Unflatten0.eq.Zero)
- [comm](?lemma=Vector.Zero.eq.Unflatten0)
-/
@[path, comm]
private lemma main
  [Zero α]
-- given
  (m n : ℕ) :
-- imply
  (0 : List.Vector α (m * n)).unflatten = 0 := by
-- proof
  repeat rw [Zero.eq.Replicate]
  apply UnflattenReplicate.eq.ReplicateReplicate

@[path, comm]
private lemma Fun
  [Zero α]
-- given
  (m n : ℕ) :
-- imply
  (0 : Fin (m * n) → α).unflatten = 0 := by
-- proof
  funext i j
  rfl


-- created on 2025-11-30
-- updated on 2026-12-09
