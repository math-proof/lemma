import Lemma.Nat.Lt0Mul.of.Gt_0.Gt_0
import Lemma.Int.GtNeg_0.Lt_0
open Nat Int


@[path]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  {a b : α}
-- given
  (h₀ : a < 0)
  (h₁ : b < 0) :
-- imply
  0 < a * b := by
-- proof
  have h₀ := GtNeg_0.Lt_0 h₀
  have h₁ := GtNeg_0.Lt_0 h₁
  have h := Lt0Mul.of.Gt_0.Gt_0 h₀ h₁
  simp at h
  exact h


-- created on 2024-11-25
-- updated on 2026-12-31
