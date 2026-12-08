import Instance.Data.Vector.Basic.Arithmetic
import Instance.Data.Fin.Arithmetic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Theorem.Data.Vector.Basic


/--
attribute generated:
- [path](?lemma=Vector.GetAdd.eq.AddGet)
- [fin](?lemma=Vector.GetAdd.eq.AddGet)
-/
@[path, fin]
private lemma main
  [Add α]
-- given
  (x : List.Vector α n)
  (a : α)
  (i : Fin n) :
-- imply
  (x + a)[i] = x[i] + a := by
-- proof
  simp [HAdd.hAdd]

@[path, Fun]
private lemma Fun
  [Add α]
-- given
  (x : Fin n → α)
  (a : α)
  (i : Fin n) :
-- imply
  (x + a)[i] = x[i] + a := by
-- proof
  rfl


-- created on 2025-11-30
-- updated on 2026-11-29
