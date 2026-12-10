module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma left
  [LinearOrder α]
-- given
  (a b : α) :
-- imply
  a ⊓ b ≤ a := by
-- proof
  simp

@[path]
private lemma main
  [LinearOrder α]
-- given
  (a b : α) :
-- imply
  a ⊓ b ≤ b := by
-- proof
  simp


-- created on 2023-04-23
-- updated on 2026-12-10
