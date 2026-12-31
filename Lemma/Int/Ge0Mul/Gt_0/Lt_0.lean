import Lemma.Nat.Le.of.Lt
import Lemma.Nat.Gt0Mul.Gt_0.Lt_0
open Nat Int


@[path]
private lemma main
  [MulZeroClass α]
  [Preorder α]
  [MulPosStrictMono α]
  {x y : α}
-- given
  (h₀ : x < 0)
  (h₁ : y > 0) :
-- imply
  0 ≥ x * y := by
-- proof
  apply Le.of.Lt
  apply Gt0Mul.Gt_0.Lt_0 h₀ h₁


-- created on 2025-03-24
-- updated on 2026-12-31
