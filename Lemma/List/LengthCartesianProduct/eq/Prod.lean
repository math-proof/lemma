module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.LengthProduct.eq.ProdMap
public import Lemma.List.EqMapMap
open List
public section


@[path]
private lemma main
-- given
  (s : List ℕ) :
-- imply
  s.cartesianProduct.length = s.prod := by
-- proof
  unfold List.cartesianProduct
  rw [LengthProduct.eq.ProdMap]
  congr
  rw [EqMapMap]


-- created on 2025-06-11
-- updated on 2026-11-29
