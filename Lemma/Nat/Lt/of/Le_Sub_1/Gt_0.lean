module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr
public section


@[path, comm 2]
private lemma main
  {x y : ℕ}
-- given
  (h₀ : y > 0)
  (h₁ : x ≤ y - 1) :
-- imply
  x < y := by
-- proof
  rwa [Nat.le_sub_one_iff_lt h₀] at h₁


-- created on 2025-05-07
-- updated on 2026-11-29
