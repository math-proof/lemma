import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.Subset.is.All_In)
- [comm](?lemma=Set.Subset.is.All_In)
- [mp](?lemma=Set.Subset.is.All_In)
- [mpr](?lemma=Set.Subset.is.All_In)
-/
@[path, comm, mp, mpr]
private lemma main
  {A B : Set α} :
-- imply
  A ⊆ B ↔ ∀ x ∈ A, x ∈ B :=
-- proof
  Iff.of_eq Set.subset_def


-- created on 2018-03-27
