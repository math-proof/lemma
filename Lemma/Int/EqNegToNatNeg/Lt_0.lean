import Lemma.Int.EqNegToNatNeg.Le_0
import Lemma.Nat.Le.of.Lt
open Int Nat


@[path]
private lemma main
  {z : ℤ}
-- given
  (h : z < 0) :
-- imply
  -(-z).toNat = z := 
-- proof
  EqNegToNatNeg.Le_0 (Le.of.Lt h)


-- created on 2025-10-30
-- updated on 2026-12-30
