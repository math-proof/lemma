module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {a b : Fin n}
-- given
  (h : a.val = b.val) :
-- imply
  a = b := by
-- proof
  apply Fin.eq_of_val_eq h


-- created on 2024-07-01
-- updated on 2026-11-29
