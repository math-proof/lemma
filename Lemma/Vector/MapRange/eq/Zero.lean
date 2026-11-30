import Lemma.Vector.Replicate.eq.MapRange
import Lemma.Vector.Zero.eq.Replicate
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (n : ℕ) :
-- imply
  (List.Vector.range n).map (fun _ => 0) = (0 : List.Vector α n) := by
-- proof
  rw [Zero.eq.Replicate]
  rw [Replicate.eq.MapRange]

@[path]
private lemma Fun
  [Zero α]
-- given
  (n : ℕ) :
-- imply
  (Function.range n).map (fun _ => (0 : α)) = (0 : Fin n → α) :=
-- proof
  rfl


-- created on 2025-11-30
-- updated on 2026-11-30
