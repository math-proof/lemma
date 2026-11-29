import Lemma.Set.In_Finset.is.OrEqS
import Lemma.Set.In_Insert.is.Eq.ou.In
open Set


/--
attribute generated:
- [path](?lemma=Set.In_Finset.is.Or_OrEqS)
- [comm](?lemma=Set.In_Finset.is.Or_OrEqS)
- [mp](?lemma=Set.In_Finset.is.Or_OrEqS)
- [mpr](?lemma=Set.In_Finset.is.Or_OrEqS)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (a b c e : α) :
-- imply
  e ∈ ({a, b, c} : Set α) ↔ e = a ∨ e = b ∨ e = c := by
-- proof
  rw [In_Insert.is.Eq.ou.In, In_Finset.is.OrEqS]


-- created on 2026-08-31
