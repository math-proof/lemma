import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Finset.is.OrEqS)
- [comm](?lemma=Set.In_Finset.is.OrEqS)
- [mp](?lemma=Set.In_Finset.is.OrEqS)
- [mpr](?lemma=Set.In_Finset.is.OrEqS)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (a b e : α) :
-- imply
  e ∈ ({a, b} : Set α) ↔ e = a ∨ e = b := by
-- proof
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]


-- created on 2018-11-18
-- updated on 2026-10-26
