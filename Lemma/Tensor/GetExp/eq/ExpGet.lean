import Lemma.Tensor.LengthExp.eq.Length
import Lemma.Tensor.GetTensorMapData.eq.TensorMapDataGet
open Exp Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetExp.eq.ExpGet)
- [fin](?lemma=Tensor.GetExp.eq.ExpGet.fin)
- [comm](?lemma=Tensor.ExpGet.eq.GetExp)
- [fin.comm](?lemma=Tensor.ExpGet.eq.GetExp.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [Exp α]
  {X : Tensor α s}
-- given
  (i : Fin X.length) :
-- imply
  (exp X)[i]'(by simp [LengthExp.eq.Length]) = exp X[i] := by
-- proof
  apply GetTensorMapData.eq.TensorMapDataGet

@[path, comm]
private lemma ndarray
  [Exp α]
  {X : NDArray α s}
-- given
  (i : Fin X.length) :
-- imply
  (exp X)[i]'(by simp [LengthExp.eq.Length.ndarray]) = exp X[i] := by
-- proof
  cases s with
  | nil => exact Fin.elim0 i
  | cons n s => rfl


-- created on 2025-10-08
-- updated on 2026-12-14
