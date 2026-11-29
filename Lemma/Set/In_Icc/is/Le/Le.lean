import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Icc.is.Le.Le)
- [comm](?lemma=Set.In_Icc.is.Le.Le)
- [mp](?lemma=Set.In_Icc.is.Le.Le)
- [mpr](?lemma=Set.In_Icc.is.Le.Le)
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
