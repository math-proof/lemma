module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx
public import Lemma.Nat.EqAdd_Sub.of.Ge
open List Nat
public section


@[path]
private lemma main
  {a : List α}
-- given
  (h : a.length ≤ i)
  (b : List α) :
-- imply
  (a ++ b).eraseIdx i = a ++ b.eraseIdx (i - a.length) := by
-- proof
  have := EraseIdxAppend.eq.Append_EraseIdx a b (i - a.length)
  rwa [EqAdd_Sub.of.Ge (by omega)] at this


-- created on 2025-10-31
-- updated on 2026-11-29
