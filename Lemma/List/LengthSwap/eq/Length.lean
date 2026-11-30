module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Batteries.Data.List.Lemmas
public section


@[path]
private lemma main
-- given
  (s : List α)
  (i j : ℕ) :
-- imply
  (s.swap i j).length = s.length := by
-- proof
  apply List.length_swap


-- created on 2025-05-12
-- updated on 2026-11-29
