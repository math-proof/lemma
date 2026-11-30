import Lemma.Vector.EqGetRange
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetSlice.eq.MapRange)
- [fin](?lemma=Vector.GetSlice.eq.MapRange)
-/
@[path, fin]
private lemma main
  {N : ℕ}
-- given
  (v : List.Vector α N)
  (s : Slice) :
-- imply
  v.getSlice s = (List.Vector.range (s.length N)).map fun i => v[(List.Vector.indices s N)[i]] := by
-- proof
  unfold List.Vector.getSlice
  ext i
  simp [GetElem.getElem, EqGetRange.fin, List.Vector.length]

@[path, Fun]
private lemma Fun
  {N : ℕ}
-- given
  (v : Fin N → α)
  (s : Slice) :
-- imply
  Function.getSliceFin v s = (Function.range (s.length N)).map fun i => v[(Slice.indices s N)[i]] := by
-- proof
  funext i
  rfl


-- created on 2026-08-07
-- updated on 2026-11-30
