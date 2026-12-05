module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.Sub.eq.Add_Neg)
- [comm](?lemma=Int.Add_Neg.eq.Sub)
-/
@[path, comm]
private lemma main
  [SubNegMonoid α]
-- given
  (a b : α) :
-- imply
  a - b = a + -b :=
-- proof
  sub_eq_add_neg a b


-- created on 2024-07-01
-- updated on 2026-12-05
