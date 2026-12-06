module
public import Instance.Data.Int.Integers
public import Initialize.Tactic.Attr.Basic
open Nat


@[path]
private lemma main
  [IntegerRing Z]
-- given
  (k m n : Z) :
-- imply
  k % (m * n) % n = k % n :=
-- proof
  IntegerRing.mod_mul

@[path]
private lemma left
  [IntegerRing Z]
-- given
  (k m n : Z) :
-- imply
  k % (n * m) % n = k % n := by
-- proof
  rw [mul_comm n m]
  exact main k m n


-- created on 2025-11-14
-- updated on 2026-12-06
