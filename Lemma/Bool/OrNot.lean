import Lemma.Bool.Imp.is.OrNot
open Bool


@[path]
private lemma main
  {p q : Prop}
-- given
  (h : p → q) :
-- imply
  ¬ p ∨ q :=
-- proof
  OrNot.of.Imp h


-- created on 2018-01-31
