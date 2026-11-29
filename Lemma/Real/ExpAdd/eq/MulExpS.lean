import Initialize.Tactic.Attr.Basic
import Instance.Analysis.SpecialFunctions.Exponential
open Exp


/--
attribute generated:
- [path](?lemma=Real.ExpAdd.eq.MulExpS)
- [comm](?lemma=Real.ExpAdd.eq.MulExpS)
-/
@[path, comm]
private lemma main
  [Exp R]
  {a b : R} :
-- imply
  exp (a + b) = exp a * exp b :=
-- proof
  Exp.exp_add a b


-- created on 2018-08-28
-- updated on 2026-08-22
