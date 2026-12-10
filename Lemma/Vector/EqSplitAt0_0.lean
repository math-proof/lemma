import Lemma.Vector.EqCast_0'0.of.Eq
import Lemma.Vector.Unflatten0.eq.Zero
open Vector


@[path]
private lemma main
  [Zero α]
-- given
  (s : List ℕ) :
-- imply
  (0 : List.Vector α s.prod).splitAt i = 0 := by
-- proof
  simp [List.Vector.splitAt]
  rw [Zero.eq.Unflatten0]
  congr
  apply EqCast_0'0.of.Eq
  simp

@[path]
private lemma Fun
  [Zero α]
-- given
  (s : List ℕ) :
-- imply
  (0 : Fin s.prod → α).splitAt i = 0 := by
-- proof
  funext a b
  rfl


-- created on 2026-06-11
-- updated on 2026-12-10
