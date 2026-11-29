module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
-- given
  (s : List α)
  (i : ℕ) :
-- imply
  (s.drop i).length = s.length - i := by
-- proof
  apply List.length_drop


-- created on 2025-06-07
-- updated on 2026-11-29
