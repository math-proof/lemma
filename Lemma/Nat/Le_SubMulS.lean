module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.Le_SubMulS.of.Lt
open Nat


@[path]
private lemma left
  {m n : ℕ}
  {i : Fin n} :
-- imply
  m ≤ m * n - m * i := by
-- proof
  apply Le_SubMulS.of.Lt.left i.isLt

@[path]
private lemma main
  {m n : ℕ}
  {i : Fin n} :
-- imply
  m ≤ n * m - i * m := by
-- proof
  apply Le_SubMulS.of.Lt i.isLt


-- created on 2025-05-06
-- updated on 2026-12-10
