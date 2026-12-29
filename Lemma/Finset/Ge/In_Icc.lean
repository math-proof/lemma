import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Preorder α] [LocallyFiniteOrder α]
  {a b : α}
-- given
  (h : x ∈ Finset.Icc a b) :
-- imply
  x ≥ a := by
-- proof
  simpa using (Finset.mem_Icc.mp h).1


-- created on 2025-12-30
