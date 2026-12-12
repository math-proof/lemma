import Lemma.Vector.HEq.of.Val
import Lemma.Tensor.ValDataGetToVector.eq.ValArraySliceData
open Tensor Vector Nat


/--
attribute generated:
- [path](?lemma=Tensor.DataGetToVector.as.ArraySliceData)
- [comm](?lemma=Tensor.ArraySliceData.as.DataGetToVector)
-/
@[path, comm]
private lemma main
-- given
  (X : Tensor α (s₀ :: s))
  (i : Fin s₀) :
-- imply
  X.toVector[i].data ≃ X.data.array_slice (i * s.prod) s.prod := by
-- proof
  constructor
  .
    simp_all
    apply Le_SubMulS
  .
    apply HEq.of.Val
    apply ValDataGetToVector.eq.ValArraySliceData

@[path]
private lemma ndarray
-- given
  (X : NDArray α (s₀ :: s))
  (i : Fin s₀) :
-- imply
  Function.SEq (X.toVector i).data
    (Function.array_slice X.data (i * s.prod) s.prod) :=
-- proof
  ValDataGetToVector.eq.ValArraySliceData.ndarray X i


-- created on 2025-05-23
-- updated on 2026-12-12
