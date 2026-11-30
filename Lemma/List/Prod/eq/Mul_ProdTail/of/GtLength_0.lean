module
public import Initialize.Tactic.Attr.Basic
public import Theorem.List.EqCons_Tail.of.GtLength_0
public import Lemma.List.ProdCons.eq.Mul_Prod
open List
public section


@[path, comm]
private lemma main
  [Mul α] [One α]
  {s : List α}
-- given
  (h : s.length > 0) :
-- imply
  s.prod = s[0] * s.tail.prod := by
-- proof
  conv_lhs => rw [Eq_Cons_Tail.of.GtLength_0 h]
  rw [ProdCons.eq.Mul_Prod]


-- created on 2025-06-09
-- updated on 2026-11-29
