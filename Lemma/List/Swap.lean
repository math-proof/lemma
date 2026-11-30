module
public import Initialize.Tactic.Attr.Basic
public import Batteries.Data.List.Lemmas
public section


@[path]
private lemma main
-- given
  (s : List α)
  (i j : ℕ) :
-- imply
  s.swap i j = s.swap j i := by
-- proof
  apply List.swap_comm


-- created on 2025-05-16
-- updated on 2026-11-29
