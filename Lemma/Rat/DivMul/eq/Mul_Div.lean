import Initialize.Tactic.Attr.Basic
import Mathlib.Algebra.Field.Defs


/--
attribute generated:
- [path](?lemma=Rat.DivMul.eq.Mul_Div)
- [comm](?lemma=Rat.Mul_Div.eq.DivMul)
-/
@[path, comm]
private lemma main
  [DivInvMonoid α]
-- given
  (a b c : α) :
-- imply
  a * b / c = a * (b / c) :=
-- proof
  mul_div_assoc a b c

@[path, comm]
private lemma Comm
  [Semifield α]
-- given
  (a b c : α) :
-- imply
  b * a / c = a * (b / c) := by
-- proof
  rw [← main]
  rw [mul_comm]


-- created on 2024-07-01
-- updated on 2026-12-04
