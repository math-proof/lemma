import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Preorder α] [LocallyFiniteOrder α]
  {a b : α}
-- given
  (h₀ : x ∈ Finset.Ioo a b) :
-- imply
  x > a :=
-- proof
  (Finset.mem_Ioo.mp h₀).1


-- created on 2025-12-30
