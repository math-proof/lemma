module
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Rat.DivNeg.eq.NegDiv)
- [comm](?lemma=Rat.DivNeg.eq.NegDiv)
-/
@[path, comm]
private lemma main
  [DivisionMonoid α] [HasDistribNeg α]
-- given
  (a b : α) :
-- imply
  -a / b = -(a / b) :=
-- proof
  neg_div b a


-- created on 2024-07-01
-- updated on 2026-11-29
