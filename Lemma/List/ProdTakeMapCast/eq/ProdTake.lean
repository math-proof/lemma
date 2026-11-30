module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  [Semiring α]
-- given
  (s : List ℕ)
  (i : ℕ) :
-- imply
  ((s.map (Nat.cast (R := α))).take i).prod = (s.take i).prod := by
-- proof
  simp [List.map_take]


-- created on 2025-11-09
-- updated on 2026-11-29
