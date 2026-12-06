import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Ioo.is.Lt.Lt)
- [comm](?lemma=Set.Lt.Lt.is.In_Ioo)
- [mp](?lemma=Set.Lt.Lt.of.In_Ioo)
- [mpr](?lemma=Set.In_Ioo.of.Lt.Lt)
-/
@[path, comm, mp, mpr]
private lemma main
  [Preorder α]
-- given
  (a b : α) :
-- imply
  x ∈ Ioo a b ↔ a < x ∧ x < b := by
-- proof
  rfl


-- created on 2025-03-02
