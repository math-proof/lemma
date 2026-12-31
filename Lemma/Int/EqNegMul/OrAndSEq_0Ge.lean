import Lemma.Rat.EqMul.OrAndSEq_0Ge
import Lemma.Int.EqNeg_0.Eq_0
open Int Rat


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  {x y : α}
-- given
  (h : x = 0 ∧ y ≥ 0 ∨ y = 0 ∧ x ≥ 0) :
-- imply
  -(x * y) = 0 := by
-- proof
  have := EqMul.OrAndSEq_0Ge h
  apply EqNeg_0.Eq_0 this


-- created on 2025-04-19
