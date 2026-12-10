import Lemma.List.All_Eq_HeadD.of.IsConstant
import Lemma.List.IsConstantTail.of.IsConstant
import Lemma.List.Expr.in.Cons
import Lemma.List.EqCons_Tail.of.NeLength_0
open List


@[path]
private lemma main
  {s : List α}
  {p: α → Prop}
-- given
  (h_ne: s.length ≠ 0)
  (h_all : ∀ t ∈ s, p t) :
-- imply
  p s[0] := by
-- proof
  cases s with
  | nil => contradiction
  | cons head tail =>
    apply h_all head
    simp


-- created on 2024-07-01
-- updated on 2026-12-10
