module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.CeilSub.eq.Sub_Floor
public import Lemma.Nat.Ne_0.of.Gt
public import Lemma.Rat.FloorDiv.eq.Zero.of.Lt
public import Theorem.Rat.Sub_Div.eq.DivSubMul.of.Ne_0
open Nat Rat
public section


@[path]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
  {m n j : ℕ}
-- given
  (h : j < n) :
-- imply
  ⌈(m * n - j : α) / n⌉ = m := by
-- proof
  rw [DivSubMul.eq.Sub_Div.of.Ne_0]
  ·
    rw [CeilSub.eq.Sub_Floor]
    simp [FloorDiv.eq.Zero.of.Lt h]
  ·
    simp
    apply Ne_0.of.Gt h


-- created on 2025-11-08
-- updated on 2026-11-29
