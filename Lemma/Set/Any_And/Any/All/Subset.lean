import Lemma.Bool.Any_And.Any.All.All_Function
open Bool


@[path]
private lemma main
  {p q : α → Prop}
  {A S : Set α}
-- given
  (h₀ : A ⊆ S)
  (h₁ : ∀ x ∈ S, p x)
  (h₂ : ∃ x ∈ A, q x) :
-- imply
  ∃ x ∈ A, p x ∧ q x :=
-- proof
  Any_And.Any.All.All_Function h₀ h₁ h₂


-- created on 2018-12-03
-- updated on 2026-12-14
