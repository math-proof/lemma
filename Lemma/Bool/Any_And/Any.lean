import Syntax.Logic.Quantifier.ExistsWhere
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q : α → Prop}
-- given
  (h : ∃ x | p x, q x) :
-- imply
  ∃ x, p x ∧ q x :=
-- proof
  h


-- created on 2018-02-16
-- updated on 2026-12-14
