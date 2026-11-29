import Lemma.Vector.UnflattenReplicate.eq.ReplicateReplicate
import Lemma.Vector.Zero.eq.Replicate
open Vector


/--
attribute generated:
- [path](?lemma=Vector.Unflatten0.eq.Zero)
- [comm](?lemma=Vector.Unflatten0.eq.Zero)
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


-- created on 2025-11-30
-- updated on 2026-11-20
