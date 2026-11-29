module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.MulAdd.eq.AddMulS
open Nat
public section


/--
attribute generated:
- [path](?lemma=Nat.AddMul.eq.MulAdd_1)
- [comm](?lemma=Nat.AddMul.eq.MulAdd_1)
-/
@[path, comm]
private lemma main
  [Semiring α]
  {k d : α} :
-- imply
  k * d + d = (k + 1) * d := by
-- proof
  simp [MulAdd.eq.AddMulS]


-- created on 2025-03-30
-- updated on 2026-11-29
