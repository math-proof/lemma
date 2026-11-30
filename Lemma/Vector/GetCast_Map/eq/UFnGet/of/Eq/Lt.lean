import Def.Data.Vector.Basic
import Lemma.Vector.GetCast.eq.Get.of.Eq
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt)
- [fin](?lemma=Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt)
-/
@[path, fin]
private lemma main
-- given
  (h_i : i < n)
  (h : n = n')
  (v : List.Vector α n)
  (f : α → β) :
-- imply
  (cast (congrArg (List.Vector β) h) (v.map f))[i] = f v[i] := by
-- proof
  simp [GetElem.getElem]
  simp [GetCast.eq.Get.of.Eq.fin h]

@[path, Fun]
private lemma Fun
  {i : Fin n'}
-- given
  (h : n = n')
  (v : Fin n → α)
  (f : α → β) :
-- imply
  (cast (congrArg (fun k => Fin k → β) h) (v.map f))[i] = f v[i.cast h.symm] := by
-- proof
  simp
  aesop


-- created on 2025-07-15
-- updated on 2026-11-29
