import Lemma.Set.AndNotSIn.of.NotIn_Union
import Lemma.Bool.NotOr.is.AndNotS
open Set Bool


/--
attribute generated:
- [path](?lemma=Set.In_Union.is.OrInS)
- [comm](?lemma=Set.OrInS.is.In_Union)
- [mp](?lemma=Set.OrInS.of.In_Union)
- [mpr](?lemma=Set.In_Union.of.OrInS)
-/
@[path, comm, mp, mpr]
private lemma main
  {A B : Set α}
  {e : α} :
-- imply
  e ∈ A ∪ B ↔ e ∈ A ∨ e ∈ B := by
-- proof
  constructor <;>
    intro h
  .
    rwa [Set.mem_union] at h
  .
    by_contra h
    have := AndNotSIn.of.NotIn_Union h
    contradiction


-- created on 2023-04-18
-- updated on 2025-05-01
