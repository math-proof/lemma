module
public import Mathlib
public import Theorem.Data.Set.Sets
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Set.In_Ioc.is.Lt.Le)
- [comm](?lemma=Set.In_Ioc.is.Lt.Le)
- [mp](?lemma=Set.In_Ioc.is.Lt.Le)
- [mpr](?lemma=Set.In_Ioc.is.Lt.Le)
-/
@[path, comm, mp, mpr]
private lemma main
  [Preorder α]
-- given
  (a b : α) :
-- imply
  x ∈ Ioc a b ↔ a < x ∧ x ≤ b := by
-- proof
  rfl


-- created on 2025-03-02
-- updated on 2026-11-29
