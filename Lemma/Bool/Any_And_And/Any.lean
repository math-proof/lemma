import Initialize.Tactic.Attr.Basic
import Syntax.Logic.Quantifier.ExistsWhere


@[path]
private lemma main
  {f : α → Prop}
  {g : β → Prop}
  {r : α → β → Prop}
-- given
  (h : ∃ x ∈ {x | f x}, ∃ y ∈ {y | g y}, r x y) :
-- imply
  ∃ x ∈ {x | f x}, ∃ y ∈ {y | g y}, r x y ∧ f x ∧ g y := by
-- proof
  obtain ⟨x, hx, y, hy, hr⟩ := h
  exact ⟨x, hx, y, hy, hr, hx, hy⟩

@[path]
private lemma exists_and_and_of_exists_exists
  {p : α → Prop}
  {q : β → Prop}
  {r : α → β → Prop}
-- given
  (h : ∃ y | q y, ∃ x | p x, r x y) :
-- imply
  ∃ x y, p x ∧ q y ∧ r x y := by
-- proof
  let ⟨y, qy, x, px, rxy⟩ := h
  use x, y


-- created on 2018-03-23
-- updated on 2026-12-14
