import Lemma.Nat.EqMulDiv.of.Dvd
open Nat


@[path]
private lemma main
  [IntegerRing Z]
  {a b : Z}
-- given
  (h : a ∣ b) :
-- imply
  a * (b / a) = b := by
-- proof
  rw [mul_comm]
  apply EqMulDiv.of.Dvd h


-- created on 2025-07-12
-- updated on 2026-12-04
