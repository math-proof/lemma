import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Ioo.is.Lt.Lt)
- [comm](?lemma=Set.In_Ioo.is.Lt.Lt)
- [mp](?lemma=Set.In_Ioo.is.Lt.Lt)
- [mpr](?lemma=Set.In_Ioo.is.Lt.Lt)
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
