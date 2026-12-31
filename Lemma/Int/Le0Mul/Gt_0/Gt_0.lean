import Lemma.Nat.GeMul.Ge_0.Gt_0
open Int Nat


@[path]
private lemma main
  [MulZeroClass α]
  [PartialOrder α]
  [PosMulStrictMono α]
  {x y : α}
-- given
  (h₀ : x > 0)
  (h₁ : y > 0) :
-- imply
  0 ≤ x * y := by
-- proof
  apply GeMul.Ge_0.Gt_0 h₀
  apply Ge.of.Gt h₁


-- created on 2025-03-23
-- updated on 2026-12-31
