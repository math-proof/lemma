import Lemma.Bool.Any.Any_And
open Bool Nat


@[path]
private lemma main
  {p q : α → Prop}
-- given
  (h : ∃ x : α, p x ∧ q x) :
-- imply
  (∃ x : α, p x) ∧ (∃ x : α, q x) := by
-- proof
  constructor
  ·
    apply Any.Any_And.left h
  ·
    apply Any.Any_And h


-- created on 2018-08-23
-- updated on 2026-12-14
