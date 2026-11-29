import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.Lt_Abs.is.And)
- [mp](?lemma=Int.Lt_Abs.is.And)
- [mpr](?lemma=Int.Lt_Abs.is.And)
-/
@[path, mp, mpr]
private lemma main
  {x a : ℤ} :
-- imply
  |x| < a ↔ x < a ∧ x > -a :=
-- proof
  abs_lt.trans And.comm


-- created on 2026-10-07
