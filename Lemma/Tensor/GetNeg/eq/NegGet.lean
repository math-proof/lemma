import Lemma.Tensor.LengthNeg.eq.Length
import Lemma.Tensor.GetTensorMapData.eq.TensorMapDataGet
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetNeg.eq.NegGet)
- [fin](?lemma=Tensor.GetNeg.eq.NegGet.fin)
-/
@[path, fin]
private lemma main
  [Neg α]
  {X : Tensor α s}
-- given
  (i : Fin X.length) :
-- imply
  (-X)[i]'(by simp [LengthNeg.eq.Length]) = -X[i] := by
-- proof
  apply GetTensorMapData.eq.TensorMapDataGet

@[path]
private lemma ndarray
  [Neg α]
  {X : NDArray α s}
-- given
  (i : Fin X.length) :
-- imply
  (-X)[i]'(by simp [LengthNeg.eq.Length.ndarray]) = -X[i] := by
-- proof
  cases s with
  | nil => exact Fin.elim0 i
  | cons n s => rfl


-- created on 2025-10-08
-- updated on 2026-12-14
