module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Rat.DivMulS.eq.Div.of.Ne_0
public import Lemma.Rat.MulDivS.eq.DivMulS
open Nat Rat
public section


@[path]
private lemma main
  [Semifield α]
  {a : α}
-- given
  (h : a ≠ 0)
  (n d : α) :
-- imply
  (n / a) * (a / d) = n / d := by
-- proof
  rw [MulDivS.eq.DivMulS]
  rw [Mul.comm (a := a)]
  apply DivMulS.eq.Div.of.Ne_0 h


-- created on 2025-12-09
-- updated on 2026-11-29
