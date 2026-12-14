import Lemma.Tensor.LengthInv.eq.Length
import Lemma.Tensor.GetTensorMapData.eq.TensorMapDataGet
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetInv.eq.InvGet)
- [fin](?lemma=Tensor.GetInv.eq.InvGet.fin)
-/
@[path, fin]
private lemma main
  [Inv α]
  {X : Tensor α s}
-- given
  (i : Fin X.length) :
-- imply
  X⁻¹[i]'(by simp [LengthInv.eq.Length]) = X[i]⁻¹ := by
-- proof
  apply GetTensorMapData.eq.TensorMapDataGet

@[path]
private lemma ndarray
  [Inv α]
  {X : NDArray α s}
-- given
  (i : Fin X.length) :
-- imply
  X⁻¹[i]'(by simp [LengthInv.eq.Length.ndarray]) = X[i]⁻¹ := by
-- proof
  cases s with
  | nil => exact Fin.elim0 i
  | cons n s => rfl


-- created on 2025-10-08
-- updated on 2026-12-14
