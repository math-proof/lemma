import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.Abs.is.OrEqS)
- [comm](?lemma=Int.OrEqS.is.Abs)
- [mp](?lemma=Int.OrEqS.of.Abs)
- [mpr](?lemma=Int.Abs.of.OrEqS)
-/
@[path, comm, mp, mpr]
private lemma main
  [AddGroup α]
  [LinearOrder α]
  {x y : α} :
-- imply
  |y| = |x| ↔ y = x ∨ y = -x :=
-- proof
  abs_eq_abs


-- created on 2018-08-14
-- updated on 2026-10-26
