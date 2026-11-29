module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  [LinearOrder α]
  {a b : α}
-- given
  (h : a ≤ b) :
-- imply
  a ⊓ b = a := by
-- proof
  simp [h]


-- created on 2018-10-14
-- updated on 2026-11-29
