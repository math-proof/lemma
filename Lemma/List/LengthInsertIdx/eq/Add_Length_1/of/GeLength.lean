module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Add
public import Def.Data.List.List.Basic
open Nat
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length ≥ i)
  (a : α) :
-- imply
  (s.insertIdx i a).length = s.length + 1 := by
-- proof
  apply List.length_insertIdx_of_le_length h a


-- created on 2026-07-12
-- updated on 2026-11-29
