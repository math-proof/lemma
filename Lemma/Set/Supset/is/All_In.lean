import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.Supset.is.All_In)
- [comm](?lemma=Set.All_In.is.Supset)
- [mp](?lemma=Set.All_In.of.Supset)
- [mpr](?lemma=Set.Supset.of.All_In)
-/
@[path, comm, mp, mpr]
private lemma main
  {A B : Set α} :
-- imply
  A ⊇ B ↔ ∀ x ∈ B, x ∈ A :=
-- proof
  Iff.rfl


-- created on 2018-03-30
