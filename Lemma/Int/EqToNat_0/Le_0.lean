module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {n : ℤ}
-- given
  (h : n ≤ 0) :
-- imply
  n.toNat = 0 := by
-- proof
  apply Int.toNat_of_nonpos h


-- created on 2025-05-05
-- updated on 2026-11-29
