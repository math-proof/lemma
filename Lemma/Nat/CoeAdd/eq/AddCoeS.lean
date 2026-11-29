module
public import Initialize.Tactic.Attr.Basic
public section


/--
| attributes | lemma |
| :---: | :---: |
| path | [Nat.CoeAdd.eq.AddCoeS](?lemma=Nat.CoeAdd.eq.AddCoeS) |
| comm | [Nat.AddCoeS.eq.CoeAdd](?lemma=Nat.CoeAdd.eq.AddCoeS) |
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
