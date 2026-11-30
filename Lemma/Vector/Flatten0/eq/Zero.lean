import Lemma.Vector.FlattenReplicateReplicate.eq.Replicate
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (m n : ℕ) :
-- imply
  (0 : List.Vector (List.Vector α n) m).flatten = 0 := by
-- proof
  repeat rw [Zero.eq.Replicate]
  apply FlattenReplicateReplicate.eq.Replicate

/-- The function view of `Flatten0`: flattening the zero matrix is zero. -/
@[path]
private lemma Fun
  [Zero α]
-- given
  (m n : ℕ) :
-- imply
  Function.flatten (0 : Fin m → Fin n → α) = 0 := by
-- proof
  funext i
  simp [Function.flatten]


-- created on 2025-11-30
-- updated on 2026-11-30
