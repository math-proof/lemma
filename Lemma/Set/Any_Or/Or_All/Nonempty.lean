import Lemma.Set.Any_Or.Or_Any
import Lemma.Set.Any.All.Nonempty
open Bool Set


@[path]
private lemma main
  {A : Set α}
  {f g : α → Prop}
-- given
  (h₀ : A.Nonempty)
  (h₁ : (∃ x ∈ A, g x) ∨ ∀ x, f x) :
-- imply
  ∃ x ∈ A, g x ∨ f x :=
-- proof
  h₁.elim
    (fun h => Any_Or.Or_Any (Or.inl h))
    (fun h => Any_Or.Or_Any (Or.inr (Any.All.Nonempty h₀ h)))


-- created on 2020-02-19
-- updated on 2026-12-13
