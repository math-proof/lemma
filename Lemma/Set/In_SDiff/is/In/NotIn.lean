import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_SDiff.is.In.NotIn)
- [comm](?lemma=Set.In.NotIn.is.In_SDiff)
- [mp](?lemma=Set.In.NotIn.of.In_SDiff)
- [mpr](?lemma=Set.In_SDiff.of.In.NotIn)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (x : α)
  (A B : Set α) :
-- imply
  x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := by
-- proof
  simp_all


-- created on 2025-05-18
