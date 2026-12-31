import Lemma.Nat.Le.of.Lt
import Lemma.Int.EqToNat_0.Le_0
open Int Nat


@[path]
private lemma main
  {n : ℤ}
-- given
  (h : n < 0) :
-- imply
  n.toNat = 0 := by
-- proof
  have h := Le.of.Lt h
  apply EqToNat_0.Le_0 h


-- created on 2025-05-05
-- updated on 2026-12-30
