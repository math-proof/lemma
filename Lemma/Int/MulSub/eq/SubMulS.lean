module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.MulSub.eq.SubMulS)
- [comm](?lemma=Int.SubMulS.eq.MulSub)
-/
@[path, comm]
private lemma main
  [NonUnitalNonAssocRing α]
-- given
  (x a b : α) :
-- imply
  (a - b) * x = a * x - b * x :=
-- proof
  sub_mul a b x


-- created on 2024-11-26
-- updated on 2026-12-05
