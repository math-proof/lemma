import Def.Data.Vector.Basic
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin


/--
attribute generated:
- [path](?lemma=Vector.GetMap.eq.UFnGet)
- [fin](?lemma=Vector.GetMap.eq.UFnGet)
-/
@[path, fin]
private lemma main
  {β : Type*}
-- given
  (v : List.Vector α n)
  (f : α → β)
  (i : Fin n) :
-- imply
  (v.map f)[i] = f v[i] := by
-- proof
  simp

@[path, Fun]
private lemma Fun
-- given
  (v : Fin n → α)
  (f : α → β)
  (i : Fin n) :
-- imply
  (v.map f)[i] = f v[i] := by
-- proof
  rfl


-- created on 2024-07-01
-- updated on 2026-11-29
