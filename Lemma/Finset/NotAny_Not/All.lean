import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f : ι → Prop}
  {s : Finset ι}
-- given
  (h : ∀ i ∈ s, f i) :
-- imply
  ¬∃ i ∈ s, ¬(f i) := by
-- proof
  by_contra! h₁
  let ⟨i, h₂, h₃⟩ := h₁
  exact absurd (h i h₂) h₃


-- created on 2025-12-30
-- updated on 2026-12-30
