import Def.Data.Vector.Basic
import Theorem.Data.Vector.Basic


/--
attribute generated:
- [path](?lemma=Vector.MapGetSlice.eq.GetSliceMap)
- [comm](?lemma=Vector.MapGetSlice.eq.GetSliceMap)
-/
@[path, comm]
private lemma main
-- given
  (v : List.Vector α n)
  (f : α → β)
  (s : Slice) :
-- imply
  (v.getSlice s).map f = (v.map f).getSlice s := by
-- proof
  ext t
  unfold List.Vector.getSlice
  simp [GetElem.getElem, List.Vector.length, List.Vector.get_map]

@[path, comm]
private lemma Fun
-- given
  (v : Fin n → α)
  (f : α → β)
  (s : Slice) :
-- imply
  (v.getSliceFin s).map f = (v.map f).getSliceFin s := by
-- proof
  ext t
  rfl


-- created on 2026-08-15
-- updated on 2026-11-30
