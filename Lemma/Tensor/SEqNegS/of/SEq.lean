import Lemma.Bool.SEqUFnS.of.SEq
import Instance.Data.Tensor.Defs.Part2
import Instance.HEqual.NDArray.NDArray
import Notation.Logic.HEqual
open Bool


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
  apply SEqUFnS.of.SEq h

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
  apply SEqUFnS.of.SEq h


-- created on 2025-12-04
-- updated on 2026-12-11
