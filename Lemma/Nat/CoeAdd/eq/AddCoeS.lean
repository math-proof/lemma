module
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Nat.CoeAdd.eq.AddCoeS)
- [comm](?lemma=Nat.CoeAdd.eq.AddCoeS)
-/
@[path, comm]
private lemma main
  [AddMonoidWithOne α]
-- given
  (a b : ℕ) :
-- imply
  ((a + b : ℕ) : α) = a + b :=
-- proof
  Nat.cast_add a b


-- created on 2025-10-08
-- updated on 2026-11-29
