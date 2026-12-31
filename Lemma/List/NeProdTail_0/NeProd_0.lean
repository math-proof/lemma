module
public import Lemma.List.NeProdDrop.NeProd_0
public import Lemma.List.Tail.eq.Drop_1
open List
public section


@[path]
private lemma main
  [MonoidWithZero α]
  {s : List α}
-- given
  (h : s.prod ≠ 0) :
-- imply
  s.tail.prod ≠ 0 := by
-- proof
  rw [Tail.eq.Drop_1]
  apply NeProdDrop.NeProd_0 h


-- created on 2025-12-02
-- updated on 2026-12-31
