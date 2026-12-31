module
public import Lemma.Nat.Ge.of.Gt
public import Lemma.List.LengthArraySlice.eq.SubLength.LeLength_Add
open List Nat
public section


@[path]
private lemma main
  {s : List α}
  {i d : ℕ}
-- given
  (h : s.length < i + d) :
-- imply
  (s.array_slice i d).length = s.length - i := by
-- proof
  have h := Ge.of.Gt h
  apply LengthArraySlice.eq.SubLength.LeLength_Add h


-- created on 2025-05-13
-- updated on 2026-12-31
