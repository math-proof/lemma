import Lemma.Int.GeMul.Le_0.Lt_0
open Nat Int


@[path]
private lemma main
  [Semiring α]
  [PartialOrder α]
  [ExistsAddOfLE α]
  [MulPosStrictMono α]
  [AddRightStrictMono α]
  [AddRightReflectLT α]
  {x y : α}
-- given
  (h₀ : x < 0)
  (h₁ : y < 0) :
-- imply
  x * y ≥ 0 := by
-- proof
  apply GeMul.Le_0.Lt_0 h₀
  apply Ge.of.Gt h₁


-- created on 2020-01-23
