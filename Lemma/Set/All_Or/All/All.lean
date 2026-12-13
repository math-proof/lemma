import Lemma.Set.All_Or.All
open Bool Set


@[path]
private lemma given
  {A : Set α}
  {p q : α → Prop}
-- given
  (h₀ : ∀ x ∈ A, p x)
  (h₁ : ∀ x ∈ A, q x) :
-- imply
  ∀ x ∈ A, p x ∨ q x := by
-- proof
  clear h₀
  exact All_Or.All.given h₁


-- created on 2019-02-06
-- updated on 2026-12-13
