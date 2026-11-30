module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public section


@[path]
private lemma main
-- given
  (head : List α)
  (tail : List (List α)) :
-- imply
  itertools.product (head :: tail) = head.flatMap (fun h => (itertools.product tail).map (fun t => h :: t)) := by
-- proof
  unfold itertools.product
  simp_all


-- created on 2025-06-13
-- updated on 2026-11-29
