module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.CoeSub.eq.SubCoeS.of.Ge
public import Theorem.Nat.Ge.of.Gt
open Nat

public section

@[path, comm]
private lemma main
  [AddGroupWithOne Z]
  {a b : ℕ}
-- given
  (h : a > b) :
-- imply
  ((a - b : ℕ) : Z) = a - b := by
-- proof
  apply CoeSub.eq.SubCoeS.of.Ge
  apply Ge.of.Gt h


-- created on 2025-05-04
