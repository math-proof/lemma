import Lemma.Vector.GtSumExp_0
open Vector Nat Exp


@[path]
private lemma main
  [ExpPos α] [IsOrderedCancelAddMonoid α]
  [NeZero n]
-- given
  (x : List.Vector α n) :
-- imply
  (exp x).sum ≠ 0 := by
-- proof
  apply Ne.of.Gt
  apply GtSumExp_0

@[path]
private lemma Fun
  [ExpPos α] [IsOrderedCancelAddMonoid α]
  [NeZero n]
-- given
  (x : Fin n → α) :
-- imply
  (exp x).sum ≠ 0 := by
-- proof
  apply Ne.of.Gt
  apply GtSumExp_0.fun


-- created on 2025-12-04
-- updated on 2026-12-05
