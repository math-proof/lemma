module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  [DivisionCommMonoid α]
  -- given
  (a b x y : α) :
-- imply
  (a / b) * (x / y) = a * x / (b * y) := by
-- proof
  apply div_mul_div_comm a b x y


-- created on 2025-12-09
-- updated on 2026-11-29
