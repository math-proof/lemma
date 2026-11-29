module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Set.Sets
public section


@[path]
private lemma main
  [Preorder α]
  {a b : α}
-- given
  (h₀ : x ∈ Ioc a b) :
-- imply
  x ≤ b :=
-- proof
  h₀.right


-- created on 2025-03-01
-- updated on 2026-11-29
