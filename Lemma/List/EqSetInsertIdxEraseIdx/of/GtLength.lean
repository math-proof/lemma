module
public import Initialize.Tactic.Attr.Basic
public import Theorem.List.GtLengthInsertIdxEraseIdx.of.GtLength
public import Lemma.List.Set.eq.AppendTake__Cons_Drop.of.GtLength
public import Lemma.List.TakeInsertIdx.eq.Take.of.Ge
public import Lemma.List.TakeEraseIdx.eq.Take.of.Ge
public import Theorem.List.DropInsertIdx.eq.Drop.of.Lt
public import Theorem.List.DropEraseIdx.eq.Drop.of.Le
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
  rw [Set.eq.AppendTake__Cons_Drop.of.GtLength]
  .
    rw [TakeInsertIdx.eq.Take.of.Ge (by simp)]
    rw [TakeEraseIdx.eq.Take.of.Ge (by simp)]
    simp only [GetElem.getElem]
    rw [DropInsertIdx.eq.Drop.of.Lt (by simp)]
    rw [DropEraseIdx.eq.Drop.of.Le (by rfl)]
    simp
  .
    apply GtLengthInsertIdxEraseIdx.of.GtLength h


-- created on 2025-10-04
-- updated on 2026-11-29
