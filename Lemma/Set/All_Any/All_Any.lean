import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {S : Set α}
  {T : Set β}
  {p : α → β → Prop}
-- given
  (h : ∀ x ∈ S, ∃ y ∈ T, p x y) :
-- imply
  ∀ y ∈ S, ∃ x ∈ T, p y x :=
-- proof
  h


-- created on 2021-09-19
-- updated on 2026-12-13
