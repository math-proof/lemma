import Initialize.Tactic.Attr.Basic
open Nat


/--
attribute generated:
- [path](?lemma=Nat.DivDiv.eq.Div_Mul)
- [comm](?lemma=Nat.Div_Mul.eq.DivDiv)
-/
@[path, comm]
private lemma main
-- given
  (a b c : ℕ) :
-- imply
  a / b / c = a / (b * c) :=
-- proof
  Nat.div_div_eq_div_mul a b c

@[path, comm]
private lemma Comm
-- given
  (a b c : ℕ) :
-- imply
  a / b / c = a / (c * b) := by
-- proof
  rw [main]
  rw [mul_comm]


-- created on 2025-10-08
-- updated on 2026-12-04
