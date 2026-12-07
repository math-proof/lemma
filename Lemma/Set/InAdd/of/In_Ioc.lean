import Lemma.Set.In_Ioc.is.Lt.Le
open Set


@[path]
private lemma main
  [Preorder α] [Add α]
  [AddLeftMono α] [AddRightMono α]
  [AddLeftStrictMono α] [AddRightStrictMono α]
  {x a b : α}
-- given
  (h : x ∈ Ioc a b)
  (d : α) :
-- imply
  x + d ∈ Ioc (a + d) (b + d) := by
-- proof
  apply In_Ioc.of.Lt.Le
  · exact add_lt_add_left h.1 d
  · exact add_le_add_left h.2 d


-- created on 2025-03-02
-- updated on 2026-12-07
