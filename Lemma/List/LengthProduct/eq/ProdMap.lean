module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public section


@[path]
private lemma main
-- given
  (s : List (List α)) :
-- imply
  (itertools.product s).length = (s.map List.length).prod := by
-- proof
  unfold itertools.product
  induction s <;>
    simp_all [List.foldr]


-- created on 2025-06-11
-- updated on 2026-11-29
