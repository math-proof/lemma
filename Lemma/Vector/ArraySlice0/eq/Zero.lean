import Lemma.Vector.Drop0.eq.Zero
import Lemma.Vector.Take0.eq.Zero
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (n : ℕ) :
-- imply
  (0 : List.Vector α n).array_slice i j = 0 := by
-- proof
  unfold List.Vector.array_slice
  simp
  rw [Drop0.eq.Zero]
  rw [Take0.eq.Zero]

@[path]
private lemma Fun
  [Zero α]
-- given
  (n : ℕ) :
-- imply
  (0 : Fin n → α).array_slice i j = 0 := by
-- proof
  funext k
  simp [Function.array_slice]


-- created on 2025-11-30
-- updated on 2026-12-05
