module
public import Initialize.Tactic.Attr.Basic
public import Instance.Data.Int.Integers
public section


@[path]
private lemma main
  [IntegerRing Z]
-- given
  (n d : Z) :
-- imply
  d * (n / d) + n % d = n := by
-- proof
  apply IntegerRing.div_add_mod n d


-- created on 2025-11-16
-- updated on 2026-11-29
