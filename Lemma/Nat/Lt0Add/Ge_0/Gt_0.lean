import Lemma.Nat.LtAddS.of.Lt.Le
import Lemma.Nat.EqAdd_0
open Nat


@[path]
private lemma main
  [AddZeroClass α]
  [Preorder α]
  [AddLeftStrictMono α] [AddLeftMono α]
  [AddRightStrictMono α] [AddRightMono α]
  {a b : α}
-- given
  (h₀ : a > 0)
  (h₁ : b ≥ 0) :
-- imply
  0 < a + b := by
-- proof
  have h₂ := GtAddS.of.Gt.Ge h₀ h₁
  simp only [EqAdd_0] at h₂
  assumption


-- created on 2025-01-17
-- updated on 2027-01-01
