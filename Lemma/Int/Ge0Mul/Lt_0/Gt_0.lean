import Lemma.Nat.Le.of.Lt
import Lemma.Nat.LtMul.Lt_0.Gt_0
open Nat Int


@[path]
private lemma main
  [MulZeroClass α]
  [Preorder α]
  [PosMulStrictMono α]
  {x y : α}
-- given
  (h₀ : x > 0)
  (h₁ : y < 0) :
-- imply
  0 ≥ x * y := by
-- proof
  apply Le.of.Lt
  apply LtMul.Lt_0.Gt_0 h₀ h₁


-- created on 2025-03-24
-- updated on 2026-12-31
