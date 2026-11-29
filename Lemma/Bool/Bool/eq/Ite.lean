import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Bool.eq.Ite)
- [comm](?lemma=Bool.Bool.eq.Ite)
-/
@[path, comm]
private lemma main
  [Decidable p] :
-- imply
  Bool.toNat p = if p then
    1
  else
    0 := by
-- proof
  grind


-- created on 2018-01-05
