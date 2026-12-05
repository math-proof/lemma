module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Rat.Div.eq.Mul_Inv)
- [comm](?lemma=Rat.Mul_Inv.eq.Div)
-/
@[path, comm]
private lemma main
  [DivInvMonoid α]
-- given
  (a b : α) :
-- imply
  a / b = a * b⁻¹ :=
-- proof
  div_eq_mul_inv a b


-- created on 2024-07-01
-- updated on 2026-12-05
