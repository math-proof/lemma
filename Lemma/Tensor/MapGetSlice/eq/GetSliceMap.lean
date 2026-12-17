import Lemma.Tensor.GetMap.eq.MapGet
import Lemma.Tensor.MapData.eq.DataMap
import Lemma.Vector.FlattenMap.eq.MapFlatten
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.MapGetSlice.eq.GetSliceMap)
- [comm](?lemma=Tensor.GetSliceMap.eq.MapGetSlice)
-/
@[path, comm]
private lemma main
  {β : Type*}
-- given
  (X : Tensor α (n :: s))
  (f : α → β)
  (slice : Slice) :
-- imply
  (X.getSlice slice).map f = (X.map f).getSlice slice := by
-- proof
  apply Eq.of.EqDataS
  rw [DataMap.eq.MapData]
  unfold Tensor.getSlice
  simp
  erw [MapFlatten.eq.FlattenMap]
  apply congrArg List.Vector.flatten
  apply List.Vector.ext
  intro t
  rw [GetMap.eq.UFnGet.fin]
  erw [GetMap.eq.UFnGet.fin]
  erw [GetMap.eq.UFnGet.fin]
  simp [Tensor.length]
  erw [MapData.eq.DataMap]
  apply congrArg Tensor.data
  erw [MapGet.eq.GetMap]
  apply Eq.of.EqDataS
  rfl

@[path, comm]
private lemma ndarray
  {β : Type*}
-- given
  (X : NDArray α (n :: s))
  (f : α → β)
  (slice : Slice) :
-- imply
  (X.getSlice slice).map f = (X.map f).getSlice slice := by
-- proof
  rfl


-- created on 2026-08-15
-- updated on 2026-12-17
