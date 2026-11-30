module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.ModMod_Mul.eq.Mod
open Nat
public section


@[path]
private lemma main
  [IntegerRing Z]
-- given
  (n d : Z) :
-- imply
  n % d % d = n % d := by
-- proof
  have := ModMod_Mul.eq.Mod n 1 d
  simp_all


-- created on 2025-06-16
-- updated on 2026-11-29
