module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.Sub_Add.eq.SubSub)
- [comm](?lemma=Int.SubSub.eq.Sub_Add)
-/
@[path, comm]
private lemma main
  [SubtractionCommMonoid α]
-- given
  (a b c : α) :
-- imply
  a - (b + c) = a - b - c :=
-- proof
  sub_add_eq_sub_sub a b c


-- created on 2024-07-01
-- updated on 2026-12-05
