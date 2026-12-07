import Lemma.Set.In_Ioo.is.Lt.Lt
open Set


@[path]
private lemma main
  [Preorder α] [Add α]
  [AddLeftStrictMono α] [AddRightStrictMono α]
  {x a b : α}
-- given
  (h : x ∈ Ioo a b)
  (t : α) :
-- imply
  x + t ∈ Ioo (a + t) (b + t) := by
-- proof
  exact In_Ioo.of.Lt.Lt (add_lt_add_left h.1 t) (add_lt_add_left h.2 t)


-- created on 2025-08-02
-- updated on 2026-12-07
