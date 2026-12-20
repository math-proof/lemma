import Lemma.Tensor.GetToVector.eq.Get
import Lemma.Vector.EqGetRange
import Lemma.Vector.GetMap.eq.UFnGet
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.ToVector.eq.MapRange_Get)
- [fin](?lemma=Tensor.ToVector.eq.MapRange_Get.fin)
-/
@[path, fin]
private lemma main
-- given
  (X : Tensor α (n :: s)) :
-- imply
  X.toVector = (List.Vector.range n).map fun i => X[i] := by
-- proof
  simp [GetElem.getElem]
  ext i
  erw [GetMap.eq.UFnGet.fin]
  simp
  show (toVector X).get i = X.get ((List.Vector.range n).get i)
  erw [GetToVector.eq.Get.cons.fin]
  erw [EqGetRange.fin]

@[path]
private lemma ndarray
-- given
  (X : NDArray α (n :: s)) :
-- imply
  X.toVector = (Function.range n).map fun i => X[i] := by
-- proof
  rfl


-- created on 2025-09-24
-- updated on 2026-12-20
