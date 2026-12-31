import Lemma.Nat.Gt0Mul.Gt_0.Lt_0
open Int Nat


@[path]
private lemma main
  [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
  {x y : α}
-- given
  (h₀ : x > 0)
  (h₁ : y < 0) :
-- imply
  x * y < 0 := by
-- proof
  have := Gt0Mul.Gt_0.Lt_0 h₁ h₀
  rwa [mul_comm] at this


-- created on 2019-12-14
-- updated on 2026-12-04
