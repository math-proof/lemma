import Lemma.Int.AddToNatNeg.eq.ToNatSub.Le_0
import Lemma.Nat.Le.of.Lt
open Int Nat


@[path]
private lemma main
  {n : ℤ}
-- given
  (h : n < 0)
  (m : ℕ) :
-- imply
  (-n).toNat + m = (m - n).toNat := by
-- proof
  apply AddToNatNeg.eq.ToNatSub.Le_0
  apply Le.of.Lt h


-- created on 2025-07-14
-- updated on 2026-12-30
