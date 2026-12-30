import Lemma.Int.LeAbs.is.LeNeg.Le
import Lemma.Int.LeNegAbs
import Lemma.Nat.Ge.of.Ge.Ge
import Lemma.Nat.GeMax
import Lemma.Nat.Le.of.Le.Le
import Lemma.Set.In_Icc.is.Le.et.Le
open Set Int Nat


@[path]
private lemma main
  [AddCommGroup α]
  [LinearOrder α]
  [IsOrderedAddMonoid α]
  {a b : α}
-- given
  (h : x ∈ Icc a b) :
-- imply
  |x| ≤ |a| ⊔ |b| := by
-- proof
  obtain ⟨ha, hb⟩ := Le.et.Le.of.In_Icc h
  apply LeAbs.LeNeg.Le
  .
    apply (ge_trans (ge_trans ha (LeNegAbs a)) (neg_le_neg (GeMax.left |a| |b|)))
  .
    apply (le_trans hb (le_trans (GeAbs b) (GeMax |a| |b|)))


-- created on 2018-06-30
-- updated on 2026-12-30
