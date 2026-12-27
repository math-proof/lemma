import Syntax.Logic.Quantifier.ExistsWhere
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q r : α → Prop}
-- given
  (h₀ : ∀ x | r x, p x)
  (h₁ : ∃ x | r x, q x) :
-- imply
  ∃ x | r x, p x ∧ q x := by
-- proof
  let ⟨x, h_q', h_p'⟩ := h₁
  have h₀ := h₀ x
  use x
  simp_all

@[path]
private lemma set
  {A : Set α}
  {f g : α → Prop}
-- given
  (h₀ : ∀ x ∈ A, g x)
  (h₁ : ∃ x ∈ A, f x) :
-- imply
  ∃ x ∈ A, g x ∧ f x := by
-- proof
  apply main h₀ h₁


-- created on 2018-04-11
-- updated on 2026-12-14
