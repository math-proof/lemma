import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Finset.is.Eq)
- [comm](?lemma=Set.Eq.is.In_Finset)
- [mp](?lemma=Set.Eq.of.In_Finset)
- [mpr](?lemma=Set.In_Finset.of.Eq)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (a x : α) :
-- imply
  x ∈ ({a} : Set α) ↔ x = a :=
-- proof
  Set.mem_singleton_iff


-- created on 2018-10-23
-- updated on 2026-10-26
