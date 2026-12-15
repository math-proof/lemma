import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {x y : ℝ}
-- given
  (h : 0 ≤ x * y) :
-- imply
  (x ≥ 0 ∧ y ≥ 0) ∨ (x ≤ 0 ∧ y ≤ 0) :=
-- proof
  mul_nonneg_iff.mp h


-- created on 2023-04-15
