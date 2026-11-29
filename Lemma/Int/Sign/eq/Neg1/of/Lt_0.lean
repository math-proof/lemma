module
public import Initialize.Tactic.Attr.Basic
public import Instance.Data.Int.Integers
public section


@[path]
private lemma main
  {x : ℤ}
-- given
  (h : x < 0) :
-- imply
  sign x = -1 := by
-- proof
  apply Int.sign_eq_neg_one_of_neg h


-- created on 2025-03-30
-- updated on 2026-11-29
