import Lemma.Nat.EqAdd_0
import Lemma.Nat.LeAddS.of.Le.Le
open Nat


@[path]
private lemma main
  [AddZeroClass α] [Preorder α]
  [AddRightMono α] [AddLeftMono α]
  {a b : α}
-- given
  (h₀ : a ≤ 0)
  (h₁ : b ≤ 0) :
-- imply
  0 ≥ a + b := by
-- proof
  have h := LeAddS.of.Le.Le h₀ h₁
  simp only [EqAdd_0] at h
  exact h


-- created on 2024-11-25
-- updated on 2026-12-31
