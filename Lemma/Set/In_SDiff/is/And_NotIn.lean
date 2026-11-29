import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_SDiff.is.And_NotIn)
- [comm](?lemma=Set.In_SDiff.is.And_NotIn)
- [mp](?lemma=Set.In_SDiff.is.And_NotIn)
- [mpr](?lemma=Set.In_SDiff.is.And_NotIn)
-/
@[path, comm, mp, mpr]
private lemma main
  {x : α}
  {A B : Set α} :
-- imply
  x ∈ B \ A ↔ x ∈ B ∧ x ∉ A := by
-- proof
  simp [Set.mem_sdiff]


-- created on 2021-01-25
-- updated on 2026-10-26
