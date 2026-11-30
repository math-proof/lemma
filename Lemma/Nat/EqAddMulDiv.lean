module
public import Lemma.Nat.EqAddMul_Div
public import Initialize.Tactic.Attr.Basic
open Nat
public section


@[path, comm]
private lemma main
  [IntegerRing Z]
-- given
  (n d : Z) :
-- imply
  n / d * d + n % d = n := by
-- proof
  have := EqAddMul_Div n d
  grind


-- created on 2025-03-15
-- updated on 2026-11-29
