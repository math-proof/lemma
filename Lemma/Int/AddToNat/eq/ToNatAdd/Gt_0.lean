import Lemma.Int.AddToNat.eq.ToNatAdd.Ge_0
import Lemma.Nat.Ge.of.Gt
open Int Nat


@[path]
private lemma main
  {n : ℤ}
-- given
  (h : n > 0)
  (m : ℕ) :
-- imply
  n.toNat + m = (n + m).toNat := by
-- proof
  apply AddToNat.eq.ToNatAdd.Ge_0
  apply Ge.of.Gt h


-- created on 2025-07-14
-- updated on 2026-12-30
