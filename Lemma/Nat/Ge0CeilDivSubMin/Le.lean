import Lemma.Nat.LeCoeS.is.Le
import Lemma.Nat.LeMin.of.Le
import Lemma.Int.Ge0Sub.is.Le
import Lemma.Int.GtAdd_1'0
import Lemma.Rat.Div.le.Zero.of.Le_0.Gt_0
import Lemma.Int.LeCeil.is.Le
import Lemma.Nat.Min
open Int Nat Rat


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
  {h₀ h₁ : ℕ}
-- given
  (h : h₁ ≤ h₀)
  (h₂ n : ℕ) :
-- imply
  0 ≥ ⌈((h₁ : α) ⊓ (n : α) - h₀) / (h₂ + 1)⌉ := by
-- proof
  apply LeCeil.of.Le
  simp
  apply Div.le.Zero.of.Le_0.Gt_0
  .
    apply Ge0Sub.of.Le
    apply LeMin.of.Le
    apply LeCoeS.of.Le h
  .
    apply GtAdd_1'0 (R := α) h₂


@[path]
private lemma left
  [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
  {h₀ h₁ : ℕ}
-- given
  (h : h₁ ≤ h₀)
  (h₂ n : ℕ) :
-- imply
  0 ≥ ⌈((n : α) ⊓ (h₁ : α) - h₀) / (h₂ + 1)⌉ := by
-- proof
  rw [Min.comm]
  apply main h


-- created on 2025-05-28
-- updated on 2026-12-31
