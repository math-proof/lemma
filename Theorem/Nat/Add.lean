module

public import Mathlib.Algebra.Group.Semigroup

public section


public theorem Nat.Add.comm
  [AddCommMagma α]
-- given
  (a b : α) :
-- imply
  a + b = b + a :=
-- proof
  add_comm a b

public theorem Nat.Add.Comm
  [AddCommMagma α]
-- given
  (a b : α) :
-- imply
  a + b = b + a :=
-- proof
  add_comm a b


-- created on 2024-07-01
-- updated on 2026-10-26
