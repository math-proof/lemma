module
public import Initialize.Tactic.Attr.Basic
public import Mathlib


/--
attribute generated:
- [path](?lemma=Nat.Sub_Add.eq.SubSub)
- [comm](?lemma=Nat.SubSub.eq.Sub_Add)
-/
@[path, comm]
private lemma main
-- given
  (a b c : ℕ) :
-- imply
  a - (b + c) = a - b - c :=
-- proof
  Nat.sub_add_eq a b c


-- created on 2025-10-12
-- updated on 2026-12-05
