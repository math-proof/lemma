import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Preorder α]
  [AddGroup α]
  [AddLeftMono α]
  {a b c : α}
-- given
  (h₀ : c ≥ 0)
  (h : a ≤ b - c) :
-- imply
  a ≤ b :=
-- proof
  le_trans h (sub_le_self b h₀)


-- created on 2026-09-17
-- updated on 2026-12-31
