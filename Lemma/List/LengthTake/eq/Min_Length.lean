module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (s : List α)
  (n : ℕ) :
-- imply
  (s.take n).length = n ⊓ s.length := by
-- proof
  apply List.length_take


-- created on 2025-05-13
-- updated on 2026-11-29
