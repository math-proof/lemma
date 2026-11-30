module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  {a : List α}
  {b : List β}
  -- given
  (h : a.length = b.length)
  (f : α → β → γ)
  (a' : List α)
  (b' : List β) :
-- imply
  List.zipWith f (a ++ a') (b ++ b') = List.zipWith f a b ++ List.zipWith f a' b' := by
-- proof
  apply List.zipWith_append h


-- created on 2026-01-03
-- updated on 2026-11-29
