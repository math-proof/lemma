module
public import Initialize.Tactic.Attr.Basic
public import Class.Data.Int.Integers
public section


@[path]
private lemma main
  [IntegerRing Z]
  {a b : Z}
-- given
  (h : b ∣ a) :
-- imply
  a / b * b = a := by
-- proof
  apply IntegerRing.div_mul_cancel h


-- created on 2025-07-08
-- updated on 2026-11-29
