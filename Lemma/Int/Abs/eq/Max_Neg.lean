module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [AddGroup α]
  [LinearOrder α]
  {a : α} :
-- imply
  |a| = a ⊔ -a := by
-- proof
  apply abs_eq_max_neg


-- created on 2025-12-25
-- updated on 2026-11-29
