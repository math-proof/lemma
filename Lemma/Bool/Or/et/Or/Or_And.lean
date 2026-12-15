import Lemma.Bool.Or_And.is.AndOrS
open Bool


@[path]
private lemma main
  {p q r : Prop}
-- given
  (h : r ∨ (p ∧ q)) :
-- imply
  (r ∨ p) ∧ (r ∨ q) :=
-- proof
  AndOrS.is.Or_And.mpr h


-- created on 2019-04-29
-- updated on 2026-12-15
