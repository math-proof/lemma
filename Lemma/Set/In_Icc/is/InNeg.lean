import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Icc.is.InNeg)
- [comm](?lemma=Set.In_Icc.is.InNeg)
- [mp](?lemma=Set.In_Icc.is.InNeg)
- [mpr](?lemma=Set.In_Icc.is.InNeg)
- [mp.mt](?lemma=Set.In_Icc.is.InNeg)
- [mpr.mt](?lemma=Set.In_Icc.is.InNeg)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
-- given
  (x a b : α) :
-- imply
  x ∈ Icc a b ↔ -x ∈ Icc (-b) (-a) := by
-- proof
  aesop


-- created on 2018-10-06
