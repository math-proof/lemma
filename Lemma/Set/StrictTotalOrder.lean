module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Order.StrictTotalOrder
open MathlibExt.Order

/--
[StrictTotalOrder.ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Order/StrictTotalOrder.lean)
-/
@[path]
private lemma ext
  {T T' : StrictTotalOrder α}
-- given
  (h : T.lt = T'.lt) :
-- imply
  T = T' := by
-- proof
  cases T
  cases T'
  cases h
  rfl


-- created on 2026-10-20
-- updated on 2026-12-10
