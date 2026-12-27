import Initialize.Tactic.Attr.Basic
import Syntax.Logic.Quantifier.ExistsWhere


@[path]
private lemma left
  {p q : α → Prop}
-- given
  (h : ∃ x : α, p x ∧ q x) :
-- imply
  ∃ x : α, p x := by
-- proof
  let ⟨x, hLeft, hRight⟩ := h
  exact ⟨x, hLeft⟩

@[path]
private lemma main
  {p q : α → Prop}
-- given
  (h : ∃ x : α, p x ∧ q x) :
-- imply
  ∃ x : α, q x := by
-- proof
  let ⟨x, hLeft, hRight⟩ := h
  exact ⟨x, hRight⟩

@[path]
private lemma exists_sep_of_and
  {p q : α → Prop}
-- given
  (h : ∃ x, p x ∧ q x) :
-- imply
  ∃ x | p x, q x :=
-- proof
  h


-- created on 2018-04-09
-- updated on 2026-12-14
