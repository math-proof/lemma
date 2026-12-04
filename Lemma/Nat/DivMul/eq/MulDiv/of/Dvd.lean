import Lemma.Nat.DivMul.eq.Mul_Div.of.Dvd
open Nat


/--
attribute generated:
- [path](?lemma=Nat.DivMul.eq.MulDiv.of.Dvd)
- [comm](?lemma=Nat.MulDiv.eq.DivMul.of.Dvd)
-/
@[path, comm]
private lemma main
  [IntegerRing Z]
  {a b : Z}
-- given
  (h : b ∣ a)
  (c : Z) :
-- imply
  a * c / b = a / b * c := by
-- proof
  rw [mul_comm]
  rw [mul_comm (b := c)]
  apply DivMul.eq.Mul_Div.of.Dvd h


-- created on 2025-07-05
-- updated on 2026-12-04
