import Lemma.Vector.GetMap.eq.UFnGet
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetMap.eq.UFnGet.of.Lt)
- [fin](?lemma=Vector.GetMap.eq.UFnGet.of.Lt)
-/
@[path, fin]
private lemma main
-- given
  (h : i < n)
  (v : List.Vector α n)
  (f : α → β) :
-- imply
  (v.map f)[i] = f v[i] := by
-- proof
  apply GetMap.eq.UFnGet.fin (i := ⟨i, h⟩)

@[path, Fun]
private lemma Fun
-- given
  (h : i < n)
  (v : Fin n → α)
  (f : α → β) :
-- imply
  (v.map f)[i] = f v[i] := by
-- proof
  change (v.map f) ⟨i, h⟩ = f (v ⟨i, h⟩)
  rfl


-- created on 2025-06-01
-- updated on 2026-11-30
