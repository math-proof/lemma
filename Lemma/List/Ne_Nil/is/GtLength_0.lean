module
public import Lemma.Nat.Ne.of.Gt
public import Lemma.List.Ne_Nil.of.NeLength_0
open List Nat


/--
attribute generated:
- [path](?lemma=List.Ne_Nil.is.GtLength_0)
- [comm](?lemma=List.GtLength_0.is.Ne_Nil)
- [mp](?lemma=List.GtLength_0.of.Ne_Nil)
- [mpr](?lemma=List.Ne_Nil.of.GtLength_0)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (s : List α) :
-- imply
  s ≠ [] ↔ s.length > 0 := by
-- proof
  constructor <;>
    intro h
  .
    by_contra h
    simp at h
    contradiction
  ·
    apply Ne_Nil.of.NeLength_0
    exact Ne.of.Gt h


-- created on 2025-05-08
-- updated on 2026-12-08
