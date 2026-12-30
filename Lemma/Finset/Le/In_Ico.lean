import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Preorder α] [LocallyFiniteOrder α]
  {a b x : α}
-- given
  (h₀ : x ∈ Finset.Ico a b) :
-- imply
  a ≤ x :=
-- proof
  (Finset.mem_Ico.mp h₀).1


-- created on 2025-12-30
-- updated on 2026-12-30
