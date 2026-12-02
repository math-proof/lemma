import Lemma.Vector.DropReplicate.eq.Replicate
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (n : ℕ) :
-- imply
  (0 : List.Vector α n).drop d = 0 := by
-- proof
  repeat rw [Zero.eq.Replicate]
  rw [DropReplicate.eq.Replicate]

@[path]
private lemma Fun
  [Zero α]
-- given
  (n : ℕ) :
-- imply
  (0 : Fin (d + (n - d)) → α).drop d = (0 : Fin (n - d) → α) := by
-- proof
  ext i
  simp [Function.drop]


-- created on 2025-11-30
-- updated on 2026-12-02
