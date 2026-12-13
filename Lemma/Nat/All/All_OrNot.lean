import Syntax.Logic.Quantifier
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q : α → Prop}
-- given
  (h : ∀ x, ¬q x ∨ p x) :
-- imply
  ∀ x | q x, p x := by
-- proof
  intro x hx
  exact (h x).resolve_left (not_not.mpr hx)


-- created on 2018-04-11
-- updated on 2026-12-13
