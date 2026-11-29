module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  [DivisionMonoid α]
-- given
  (a b : α) :
-- imply
  (a / b)⁻¹ = b / a := by
-- proof
  apply inv_div


-- created on 2025-12-08
-- updated on 2026-11-29
