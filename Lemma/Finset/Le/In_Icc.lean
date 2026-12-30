import Initialize.Tactic.Attr.Basic
import Theorem.Data.Set.Sets


@[path]
private lemma main
  [Preorder α] [LocallyFiniteOrder α]
  {a b x : α}
-- given
  (h : x ∈ Finset.Icc a b) :
-- imply
  x ≤ b :=
-- proof
  (Finset.mem_Icc.mp h).2


-- created on 2025-12-30
-- updated on 2026-12-30
