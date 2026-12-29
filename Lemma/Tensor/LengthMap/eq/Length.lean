module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.Tensor.Defs
public import Def.Data.Tensor.Defs.Part3
public import Def.ListNat.ListNat.ListNat
open Tensor


@[grind =, path]
private lemma main
-- given
  (X : Tensor α s)
  (f : α → β) :
-- imply
  (X.map f).length = X.length := by
-- proof
  unfold Tensor.length
  aesop

@[grind =, path]
private lemma ndarray
-- given
  (X : NDArray α s)
  (f : α → β) :
-- imply
  (X.map f).length = X.length := by
-- proof
  unfold NDArray.length
  aesop


-- created on 2025-12-23
-- updated on 2026-12-10
