module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.LengthArraySlice.eq.Min_SubLength
public import Theorem.Nat.SubMin.eq.MinSubS
open List Nat
public section


@[path]
private lemma main
-- given
  (s : List α)
  (i j : ℕ) :
-- imply
  (s.slice i j).length = j ⊓ s.length - i := by
-- proof
  unfold List.slice
  rw [LengthArraySlice.eq.Min_SubLength]
  rw [← SubMin.eq.MinSubS]


-- created on 2025-05-13
-- updated on 2026-11-29
