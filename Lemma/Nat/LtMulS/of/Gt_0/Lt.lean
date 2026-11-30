module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr
public section


@[path, comm 1]
private lemma main
  [Mul α] [Zero α] [Preorder α] [PosMulStrictMono α]
  {x a b : α}
-- given
  (h₀ : x > 0)
  (h₁ : a < b) :
-- imply
  x * a < x * b := by
-- proof
  apply mul_lt_mul_of_pos_left h₁ h₀


-- created on 2025-11-07
-- updated on 2026-11-29
