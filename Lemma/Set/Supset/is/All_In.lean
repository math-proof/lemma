import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.Supset.is.All_In)
- [comm](?lemma=Set.Supset.is.All_In)
- [mp](?lemma=Set.Supset.is.All_In)
- [mpr](?lemma=Set.Supset.is.All_In)
-/
@[path, comm, mp, mpr]
private lemma main
  {A B : Set α} :
-- imply
  A ⊇ B ↔ ∀ x ∈ B, x ∈ A :=
-- proof
  Iff.rfl


-- created on 2018-03-30
