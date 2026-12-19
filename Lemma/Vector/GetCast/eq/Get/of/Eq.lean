import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin


/--
attribute generated:
- [path](?lemma=Vector.GetCast.eq.Get.of.Eq)
- [fin](?lemma=Vector.GetCast.eq.Get.of.Eq)
-/
@[path, fin]
private lemma main
-- given
  (h : n = n')
  (v : List.Vector α n)
  (i : Fin n') :
-- imply
  (cast (congrArg (List.Vector α) h) v)[i] = v[i] := by
-- proof
  simp [GetElem.getElem]
  simp [List.Vector.get]
  aesop

@[path]
private lemma Fun
  {α : Sort u}
-- given
  (h : n = n')
  (v : Fin n → α)
  (i : Fin n') :
-- imply
  cast (congrArg (fun n => Fin n → α) h) v i = v (i.cast h.symm) := by
-- proof
  subst h
  rfl


-- created on 2025-07-06
-- updated on 2026-12-18
