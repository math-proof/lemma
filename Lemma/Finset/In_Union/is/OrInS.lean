import Lemma.Bool.NotOr.is.AndNotS
import Lemma.Finset.NotIn.et.NotIn.NotIn_Union
import Lemma.Set.AndNotSIn.of.NotIn_Union
open Set Bool Finset


@[path, comm, mp, mpr]
private lemma main
  [DecidableEq ι]
  {A B : Finset ι}
  {e : ι} :
-- imply
  e ∈ A ∪ B ↔ e ∈ A ∨ e ∈ B := by
-- proof
  constructor <;> 
    intro h
  ·
    rwa [Finset.mem_union] at h
  ·
    by_contra h
    have := NotIn.et.NotIn.NotIn_Union h
    rw [AndNotS.is.NotOr] at this
    contradiction


-- created on 2025-12-30
