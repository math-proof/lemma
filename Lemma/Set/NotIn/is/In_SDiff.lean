import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.NotIn.is.In_SDiff)
- [comm](?lemma=Set.NotIn.is.In_SDiff)
- [mp](?lemma=Set.NotIn.is.In_SDiff)
- [mpr](?lemma=Set.NotIn.is.In_SDiff)
-/
@[path, comm, mp, mpr]
private lemma main
  {x : α}
  {s : Set α} :
-- imply
  x ∉ s ↔ x ∈ (Set.univ : Set α) \ s := by
-- proof
  constructor
  · exact Set.mem_sdiff_of_mem (Set.mem_univ _)
  · intro h
    exact h.right


-- created on 2023-05-21
