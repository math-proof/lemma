module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Bool.HEq.of.All_HEq.Eq
open Bool
public section


@[path]
private lemma main
  {f : α → β}
  {g : α' → β}
-- given
  (h_all : ∀ (a : α), HEq (f a) (g (cast h a))) :
-- imply
  HEq f g := by
-- proof
  apply HEq.of.All_HEq.Eq <;>
    simp_all


-- created on 2025-07-16
-- updated on 2026-11-29
