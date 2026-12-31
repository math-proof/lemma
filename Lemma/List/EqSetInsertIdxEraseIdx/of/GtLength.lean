module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.Lt_LengthInsertIdxEraseIdx.GtLength
public import Lemma.List.Set.eq.Append_Cons_Drop_Add_1.GtLength
public import Lemma.List.TakeInsertIdx.eq.Take.of.Ge
public import Lemma.List.TakeEraseIdx.eq.Take.of.Ge
public import Lemma.List.DropInsertIdx.eq.Drop_Sub_1.Lt
public import Lemma.List.DropEraseIdx.eq.Drop.of.Le
open List Nat
public section


@[path]
private lemma main
  {d : ℕ}
  {s : List α}
-- given
  (h : s.length > d)
  (a : α):
-- imply
  ((s.eraseIdx d).insertIdx d a).set d s[d] = s := by
-- proof
  rw [Set.eq.Append_Cons_Drop_Add_1.GtLength]
  .
    rw [TakeInsertIdx.eq.Take.of.Ge (by simp)]
    rw [TakeEraseIdx.eq.Take.of.Ge (by simp)]
    simp only [GetElem.getElem]
    rw [DropInsertIdx.eq.Drop_Sub_1.Lt (by simp)]
    rw [DropEraseIdx.eq.Drop.of.Le (by rfl)]
    simp
  .
    apply Lt_LengthInsertIdxEraseIdx.GtLength h


-- created on 2025-10-04
-- updated on 2026-11-29
