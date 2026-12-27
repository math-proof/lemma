import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f : ι → Prop}
  {s : Finset ι}
-- given
  (h : ¬∀ i ∈ s, f i) :
-- imply
  ∃ i ∈ s, ¬(f i) := by
-- proof
  by_contra! h'
  exact (h h').elim


-- created on 2025-12-30
-- updated on 2026-12-27
