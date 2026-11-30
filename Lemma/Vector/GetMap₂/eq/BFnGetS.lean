import Def.Data.Vector.Basic
import Instance.Data.Fin.Fun
import Theorem.Data.Vector.Basic


/--
attribute generated:
- [path](?lemma=Vector.GetMap₂.eq.BFnGetS)
- [fin](?lemma=Vector.GetMap₂.eq.BFnGetS)
-/
@[path, fin]
private lemma main
-- given
  (a : List.Vector α n)
  (b : List.Vector β n)
  (f : α → β → γ)
  (i : Fin n) :
-- imply
  (a.map₂ f b)[i] = f a[i] b[i] := by
-- proof
  simp [GetElem.getElem]

@[path, Fun]
private lemma Fun
-- given
  (a : Fin n → α)
  (b : Fin n → β)
  (f : α → β → γ)
  (i : Fin n) :
-- imply
  (a.map₂ f b)[i] = f a[i] b[i] := by
-- proof
  rfl


-- created on 2026-05-03
-- updated on 2026-11-29
