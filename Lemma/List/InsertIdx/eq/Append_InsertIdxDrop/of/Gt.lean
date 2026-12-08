module
public import Lemma.List.EqAppendTake__Drop
public import Lemma.List.InsertIdxAppend.eq.Append_InsertIdx.of.LeLength
public import Lemma.List.LengthTake.eq.Min_Length
public import Lemma.Nat.EqMin.of.Le
public import Lemma.List.EqInsertIdx.of.LtLength
public import Lemma.List.EqTake.of.LeLength
public import Lemma.List.Drop.eq.Nil.of.LeLength
public import Lemma.Nat.Gt.of.Gt.Gt
public import Lemma.Nat.Ge_Min.of.Ge
public import Lemma.Nat.Sub.gt.Zero.is.Gt
open List Nat


/--
attribute generated:
- [path](?lemma=List.InsertIdx.eq.Append_InsertIdxDrop.of.Gt)
-/
@[path]
private lemma main
  {s : List α}
-- given
  (h : i > j)
  (x : α) :
-- imply
  s.insertIdx i x = s.take j ++ (s.drop j).insertIdx (i - j) x := by
-- proof
  if h_j : j ≤ s.length then
    nth_rewrite 1 [← EqAppendTake__Drop s j]
    rw [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength] <;>
      rw [LengthTake.eq.Min_Length]
    ·
      rwa [EqMin.of.Le]
    ·
      apply Ge_Min.of.Ge ∘ le_of_lt
      assumption
  else
    simp at h_j
    have h_i := Gt.of.Gt.Gt h h_j
    rw [EqInsertIdx.of.LtLength h_i]
    have h_j := le_of_lt h_j
    rw [EqTake.of.LeLength h_j]
    rw [Drop.eq.Nil.of.LeLength h_j]
    simp
    have h_ij := Sub.gt.Zero.of.Gt h
    rw [EqInsertIdx.of.LtLength h_ij]


-- created on 2025-10-03
-- updated on 2026-12-08
