import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Delta.eq.Bool)
- [comm](?lemma=Bool.Bool.eq.Delta)
-/
@[path, comm]
private lemma main
  [DecidableEq α]
-- given
  (x y : α) :
-- imply
  Bool.toNat (x = y) = Bool.toNat (x = y) := by
-- proof
  simp []


-- created on 2023-08-20
