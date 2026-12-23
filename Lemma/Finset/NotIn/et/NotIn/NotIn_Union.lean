import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [DecidableEq ι]
  {A B : Finset ι}
  {x : ι}
-- given
  (h : x ∉ A ∪ B) :
-- imply
  x ∉ A ∧ x ∉ B := by
-- proof
  simpa only [Finset.mem_union, not_or] using h


-- created on 2025-12-30
-- updated on 2026-12-23
