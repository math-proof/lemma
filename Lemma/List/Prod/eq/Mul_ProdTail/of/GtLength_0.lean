module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.EqConsGet_0Tail.GtLength_0
public import Lemma.List.ProdCons.eq.Mul_Prod
open List


/--
attribute generated:
- [path](?lemma=List.Prod.eq.Mul_ProdTail.of.GtLength_0)
- [comm](?lemma=List.Mul_ProdTail.eq.Prod.of.GtLength_0)
-/
@[path, comm]
private lemma main
  [Mul α] [One α]
  {s : List α}
-- given
  (h : s.length > 0) :
-- imply
  s.prod = s[0] * s.tail.prod := by
-- proof
  conv_lhs => rw [Eq_ConsGet_0Tail.GtLength_0 h]
  rw [ProdCons.eq.Mul_Prod]


-- created on 2025-06-09
-- updated on 2026-12-30
