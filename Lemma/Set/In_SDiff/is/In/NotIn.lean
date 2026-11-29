import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_SDiff.is.In.NotIn)
- [comm](?lemma=Set.In_SDiff.is.In.NotIn)
- [mp](?lemma=Set.In_SDiff.is.In.NotIn)
- [mpr](?lemma=Set.In_SDiff.is.In.NotIn)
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
