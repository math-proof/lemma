module
public import Initialize.Tactic.Attr.Basic
public import Instance.Data.Int.Integers
public section


@[path]
private lemma main
  [IntegerRing N]
  {a b : N}
-- given
  (h : b ≥ a) :
-- imply
  b - a + a = b := by
-- proof
  apply IntegerRing.sub_add_cancel h


-- created on 2025-03-15
-- updated on 2026-11-29
