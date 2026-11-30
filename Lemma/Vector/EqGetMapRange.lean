import Lemma.Vector.EqGetRange
open Vector


/--
attribute generated:
- [path](?lemma=Vector.EqGetMapRange)
- [fin](?lemma=Vector.EqGetMapRange)
-/
@[path, fin]
private lemma main
-- given
  (i : Fin n) :
-- imply
  ((List.Vector.range n).map f)[i] = f i := by
-- proof
  simp [GetElem.getElem]
  congr
  simp [EqGetRange.fin]

@[path, Fun]
private lemma Fun
-- given
  (i : Fin n) :
-- imply
  ((Function.range n).map f)[i] = f i := by
-- proof
  rfl


-- created on 2025-06-29
-- updated on 2026-11-29
