import Lemma.Vector.RepeatReplicate.eq.Replicate
import Lemma.Vector.Zero.eq.Replicate
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (m n : ℕ) :
-- imply
  (0 : List.Vector α n).repeat m = 0 := by
-- proof
  repeat rw [Zero.eq.Replicate]
  apply RepeatReplicate.eq.Replicate

/-- The function view of `Repeat0`: repeating the zero function is zero. -/
@[path]
private lemma Fun
  [Zero α]
-- given
  (m n : ℕ) :
-- imply
  Function.repeat (0 : Fin n → α) m = 0 := by
-- proof
  funext i
  simp [Function.repeat, Function.replicate, Function.flatten]


-- created on 2025-11-30
-- updated on 2026-11-30
