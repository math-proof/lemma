module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.Tensor.Defs.Part4
public import Instance.Data.Tensor.Defs.Part2
public section


@[path]
private lemma main
  [Mul α]
-- given
  (A B : Tensor α s) :
-- imply
  (A * B).data = A.data * B.data := by
-- proof
  rfl


-- created on 2025-05-02
-- updated on 2026-11-29
