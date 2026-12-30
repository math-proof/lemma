import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Icc.is.Le.et.Le)
- [comm](?lemma=Set.Le.et.Le.is.In_Icc)
- [mp](?lemma=Set.Le.et.Le.of.In_Icc)
- [mpr](?lemma=Set.In_Icc.of.Le.et.Le)
-/
@[path, comm, mp, mpr]
private lemma main
  [Preorder α]
-- given
  (a b : α) :
-- imply
  x ∈ Icc a b ↔ a ≤ x ∧ x ≤ b := by
-- proof
  rfl


-- created on 2025-04-27
-- updated on 2026-12-30
