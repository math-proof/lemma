module

public import Initialize.Tactic.Attr.Basic

public import Theorem.Int.LtAbsSub.is.LtSub.Lt_Add

public section

open Int


/--
attribute generated:
- [path](?lemma=Int.LtAbs.is.LtNeg.Lt)
- [comm](?lemma=Int.LtAbs.is.LtNeg.Lt)
- [mp](?lemma=Int.LtAbs.is.LtNeg.Lt)
- [mpr](?lemma=Int.LtAbs.is.LtNeg.Lt)
- [mp.left](?lemma=Int.LtAbs.is.LtNeg.Lt)
- [mp.right](?lemma=Int.LtAbs.is.LtNeg.Lt)
-/
@[comm, mp, mpr, mp.left, mp.right]
public theorem Int.LtAbs.is.LtNeg.Lt
  [AddCommGroup α]
  [LinearOrder α]
  [IsOrderedAddMonoid α]
-- given
  (x d : α) :
-- imply
  |x| < d ↔ -d < x ∧ x < d := by
-- proof
  have := LtAbsSub.is.LtSub.Lt_Add x 0 d
  simp at this
  grind


-- created on 2025-12-09
