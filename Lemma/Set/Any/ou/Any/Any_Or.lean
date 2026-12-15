import Lemma.Bool.Or.is.Any_Or
open Bool


@[path]
private lemma main
  {A : Set α}
  {f g : α → Prop}
-- given
  (h : ∃ x ∈ A, g x ∨ f x) :
-- imply
  (∃ x ∈ A, g x) ∨ ∃ x ∈ A, f x :=
-- proof
  Or.is.Any_Or.mpr h

@[path]
private lemma given
  {A : Set α}
  {f g : α → Prop}
-- given
  (h : ∃ x ∈ A, g x ∨ f x) :
-- imply
  (∃ x ∈ A, g x) ∨ ∃ x ∈ A, f x :=
-- proof
  Or.is.Any_Or.mpr h


-- created on 2020-02-17
-- updated on 2026-12-15
