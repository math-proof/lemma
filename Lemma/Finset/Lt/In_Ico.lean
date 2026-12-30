import Initialize.Tactic.Attr.Basic
import Theorem.Data.Set.Sets


@[path]
private lemma main
  [Preorder α] [LocallyFiniteOrder α]
  {a b x : α}
-- given
  (h₀ : x ∈ Finset.Ico a b) :
-- imply
  x < b :=
-- proof
  (Finset.mem_Ico.mp h₀).2


-- created on 2025-12-30
-- updated on 2026-12-30
