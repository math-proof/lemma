import Lemma.Bool.OrAnd.is.AndOrS
open Bool


@[path]
private lemma main
  {p q r : Prop}
-- given
  (h : p ∧ q ∨ r) :
-- imply
  (p ∨ r) ∧ (q ∨ r) :=
-- proof
  AndOrS.is.OrAnd.mpr h


-- created on 2025-07-19
-- updated on 2026-12-15
