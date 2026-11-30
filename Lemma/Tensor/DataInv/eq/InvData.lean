module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.Tensor.Defs.Part4
public import Instance.Data.Tensor.Defs.Part2
public section


@[path]
private lemma main
  [Inv α]
-- given
  (X : Tensor α s) :
-- imply
  X⁻¹.data = X.data⁻¹ := by
-- proof
  rfl

@[path]
private lemma ndarray
  [Inv α]
-- given
  (X : NDArray α s) :
-- imply
  X⁻¹.data = X.data⁻¹ := by
-- proof
  rfl


-- created on 2025-10-04
-- updated on 2026-11-29
