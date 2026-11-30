module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.AddMul.le.Mul.of.Lt
open Nat
public section


@[path]
private lemma main
  {n : ℕ}
  {i : Fin n} :
-- imply
  m * i + m ≤ m * n := by
-- proof
  have hi := i.isLt
  apply AddMul.le.Mul.of.Lt hi


-- created on 2025-05-06
-- updated on 2026-11-29
