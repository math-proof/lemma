import Lemma.Vector.SEq.SEq.SEqUFnS
import Instance.Data.Tensor.Exp
import Def.Data.Tensor.Defs
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool Exp Vector


@[path]
private lemma main
  [Exp α]
  {X : Tensor α s}
  {Y : Tensor α s'}
-- given
  (h : X ≃ Y) :
-- imply
  exp X ≃ exp Y := by
-- proof
  apply SEq.SEq.SEqUFnS h

@[path]
private lemma ndarray
  [Exp α]
  {X : NDArray α s}
  {Y : NDArray α s'}
-- given
  (h : X ＝ Y) :
-- imply
  (exp X) ＝ (exp Y) := by
-- proof
  change SEq _ _ at h ⊢
  apply SEq.SEq.SEqUFnS h


-- created on 2025-12-04
-- updated on 2026-12-15
