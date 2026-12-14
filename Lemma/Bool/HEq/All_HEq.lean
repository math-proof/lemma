module
public import Lemma.Bool.HEq.All_HEq.Eq
open Bool


@[path]
private lemma main
  {f : α → β}
  {g : α' → β}
-- given
  (h_all : ∀ a : α, (f a) ≍ (g (cast h a))) :
-- imply
  f ≍ g := by
-- proof
  have := h_all
  apply HEq.All_HEq.Eq <;>
    simp_all


-- created on 2025-07-16
-- updated on 2026-12-14
