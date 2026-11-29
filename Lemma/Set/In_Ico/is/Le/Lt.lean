import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Ico.is.Le.Lt)
- [comm](?lemma=Set.In_Ico.is.Le.Lt)
- [mp](?lemma=Set.In_Ico.is.Le.Lt)
- [mpr](?lemma=Set.In_Ico.is.Le.Lt)
-/
@[path, comm, mp, mpr]
private lemma main
  [Preorder α]
-- given
  (a b : α) :
-- imply
  x ∈ Ico a b ↔ a ≤ x ∧ x < b := by
-- proof
  rfl


-- created on 2023-04-16
-- updated on 2026-10-26
