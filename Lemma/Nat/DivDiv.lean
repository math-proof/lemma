import Lemma.Nat.DivDiv.eq.Div_Mul
open Nat


/--
attribute generated:
- [path](?lemma=Nat.DivDiv)
- [comm](?lemma=Nat.DivDiv.comm)
-/
@[path, comm]
private lemma main
-- given
  (a b c : ℕ) :
-- imply
  a / b / c = a / c / b := by
-- proof
  repeat rw [DivDiv.eq.Div_Mul]
  rw [mul_comm]


-- created on 2025-10-08
-- updated on 2026-12-04
