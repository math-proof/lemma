import Theorem.List.Ne_Nil.is.GtLength_0
open List


/--
attribute generated:
- [path](?lemma=List.Ne_Nil.is.GeLength_1)
- [comm](?lemma=List.Ne_Nil.is.GeLength_1)
- [mp](?lemma=List.Ne_Nil.is.GeLength_1)
- [mpr](?lemma=List.Ne_Nil.is.GeLength_1)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (s : List α) :
-- imply
  s ≠ [] ↔ s.length ≥ 1 := by
-- proof
  rw [Ne_Nil.is.GtLength_0]
  aesop


-- created on 2025-10-20
-- updated on 2026-11-23
