module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.Tensor.Defs.Part4
public import Instance.Data.Tensor.Defs.Part2
public section


@[path]
private lemma main
  [Div α]
-- given
  (X Y : Tensor α s) :
-- imply
  (X / Y).data = X.data / Y.data := by
-- proof
  aesop

@[path]
private lemma ndarray
  [Div α]
-- given
  (X Y : NDArray α s) :
-- imply
  (X / Y).data = X.data / Y.data := by
-- proof
  rfl


-- created on 2025-09-21
-- updated on 2026-11-29
