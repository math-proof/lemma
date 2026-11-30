module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  [Field α] [LinearOrder α] [IsStrictOrderedRing α]
-- given
  (a b : α) :
-- imply
  |a / b| = |a| / |b| := by
-- proof
  apply abs_div a b


-- created on 2025-12-09
-- updated on 2026-11-29
