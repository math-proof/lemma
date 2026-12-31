module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.LengthArraySlice.eq.SubLength.LtLength_Add
public import Lemma.List.EqMethodChainingArraySlice.GeLength_Add
open List
public section


@[path]
private lemma main
  {s : List α}
  {i n : ℕ} :
-- imply
  (s.array_slice i n).length = n ⊓ (s.length - i) := by
-- proof
  if h : i + n ≤ s.length then
    rw [EqMethodChainingArraySlice.GeLength_Add]
    repeat grind
  else
    rw [LengthArraySlice.eq.SubLength.LtLength_Add]
    repeat grind


-- created on 2025-05-13
-- updated on 2026-11-29
