module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.Le_Sub.is.LeAdd.of.Le
open Nat


/--
attribute generated:
- [path](?lemma=Nat.Le_Sub.of.LeAdd)
- [comm 1](?lemma=Nat.GeSub.of.Ge_Add)
-/
@[path, comm 1]
private lemma main
  {a b c : ℕ}
-- given
  (h : a + b ≤ c) :
-- imply
  a ≤ c - b := by
-- proof
  have : b ≤ c := by linarith
  exact Nat.Le_Sub.of.LeAdd.Le this (a := a) h

@[path, comm 1]
private lemma left
  {a b c : ℕ}
-- given
  (h : a + b ≤ c) :
-- imply
  b ≤ c - a := by
-- proof
  have : a ≤ c := by linarith
  exact Nat.Le_Sub.of.LeAdd.Le.left this (b := b) h


-- created on 2025-08-02
-- updated on 2026-12-09
