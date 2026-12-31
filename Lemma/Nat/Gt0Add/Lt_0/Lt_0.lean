import Lemma.Nat.EqAdd_0
import Lemma.Nat.LtAddS.of.Lt.Lt
open Nat


@[path]
private lemma main
  [AddZeroClass α]
  [Preorder α]
  [AddRightStrictMono α] [AddLeftStrictMono α]
  {a b : α}
-- given
  (h₀ : a < 0)
  (h₁ : b < 0) :
-- imply
  0 > a + b := by
-- proof
  have h := LtAddS.of.Lt.Lt h₀ h₁
  simp only [EqAdd_0] at h
  exact h


-- created on 2024-11-25
-- updated on 2026-12-31
