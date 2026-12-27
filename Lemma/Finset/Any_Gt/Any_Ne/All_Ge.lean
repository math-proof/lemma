import Initialize.Tactic.Attr.Basic
open Bool Nat Finset


@[path]
private lemma main
  [AddCommMonoid N] [LinearOrder N] [IsOrderedAddMonoid N]
  {a : N}
  {x : ι → N}
  {s : Finset ι}
-- given
  (h₀ : ∀ i ∈ s, x i ≥ a)
  (h₁ : ∃ i ∈ s, x i ≠ a) :
-- imply
  ∃ i ∈ s, x i > a := by
-- proof
  obtain ⟨i, hi, hne⟩ := h₁
  exact ⟨i, hi, lt_of_le_of_ne (h₀ i hi) (fun ha => hne ha.symm)⟩


-- created on 2025-04-06
-- updated on 2026-12-15
