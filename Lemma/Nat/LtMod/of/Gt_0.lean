module
public import Initialize.Tactic.Attr.Basic
public import Instance.Data.Int.Integers
public section


@[path]
private lemma main
  [IntegerRing Z]
  {d : Z}
-- given
  (h : d > 0)
  (n : Z) :
-- imply
  n % d < d := by
-- proof
  apply IntegerRing.mod_lt h n


-- created on 2025-03-20
-- updated on 2026-11-29
