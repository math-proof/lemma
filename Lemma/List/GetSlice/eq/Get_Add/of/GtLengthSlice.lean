module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.GetArraySlice.eq.Get_Add.of.GtLength
public import Lemma.List.LengthSlice.eq.SubMin_Length
open List Nat
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : j < (s.slice i n).length) :
-- imply
  have : i + j < s.length := by
    rw [LengthSlice.eq.SubMin_Length] at h
    apply Lt.of.Lt_Min (LtAdd.of.Lt_Sub.left h)
  (s.slice i n)[j] = s[i + j] := by
-- proof
  unfold List.slice at h ⊢
  apply GetArraySlice.eq.Get_Add.of.GtLength h


-- created on 2025-06-07
-- updated on 2026-11-29
