module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public import Lemma.List.ProductNil.eq.ListNil
open List
public section


@[path]
private lemma main :
-- imply
  [].cartesianProduct = [[]] := by
-- proof
  unfold List.cartesianProduct
  apply ProductNil.eq.ListNil


-- created on 2025-06-14
-- updated on 2026-12-03
