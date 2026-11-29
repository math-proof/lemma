import Lemma.Int.LeAbsSub.is.LeSub.Le_Add
open Int


/--
attribute generated:
- [path](?lemma=Int.LeAbs.is.LeNeg.Le)
- [comm](?lemma=Int.LeAbs.is.LeNeg.Le)
- [mp](?lemma=Int.LeAbs.is.LeNeg.Le)
- [mpr](?lemma=Int.LeAbs.is.LeNeg.Le)
-/
@[path, comm, mp, mpr]
private lemma main
  [AddCommGroup α]
  [LinearOrder α]
  [IsOrderedAddMonoid α]
-- given
  (x d : α) :
-- imply
  |x| ≤ d ↔ -d ≤ x ∧ x ≤ d := by
-- proof
  have := LeAbsSub.is.LeSub.Le_Add x 0 d
  simp at this
  grind


-- created on 2025-12-10
