module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.EqDrop_SubLength_2.GeLength_2
public import Lemma.List.EqAppendTake__Drop
open List


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length ≥ 2) :
-- imply
  s.take (s.length - 2) ++ [s[s.length - 2], s[s.length - 1]] = s := by
-- proof
  rw [Eq_Drop_SubLength_2.GeLength_2 h]
  rw [EqAppendTake__Drop]


-- created on 2026-07-04
-- updated on 2026-12-30
