import Lemma.Vector.SEq.SEq.SEqUFnS
import Instance.Data.Tensor.Defs.Part2
import Instance.HEqual.NDArray.NDArray
import Notation.Logic.HEqual
open Bool Vector


@[path]
private lemma main
  [Neg α]
  {X : Tensor α s}
  {Y : Tensor α s'}
-- given
  (h : X ≃ Y) :
-- imply
  -X ≃ -Y := by
-- proof
  apply SEq.SEq.SEqUFnS h

@[path]
private lemma ndarray
  [Neg α]
  {X : NDArray α s}
  {Y : NDArray α s'}
-- given
  (h : X ＝ Y) :
-- imply
  (-X) ＝ (-Y) := by
-- proof
  change SEq _ _ at h ⊢
  apply SEq.SEq.SEqUFnS h


-- created on 2025-12-04
-- updated on 2026-12-15
