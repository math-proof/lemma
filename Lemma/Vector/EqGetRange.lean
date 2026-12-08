import Def.Data.Vector.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector


/--
attribute generated:
- [path](?lemma=Vector.EqGetRange)
- [fin](?lemma=Vector.EqGetRange)
- [val](?lemma=Vector.EqGetRange)
-/
@[path, fin, val]
private lemma main
  {n : ℕ}
-- given
  (i : Fin n) :
-- imply
  (List.Vector.range n)[i] = i := by
-- proof
  simp [GetElem.getElem]
  simp [List.Vector.range]
  simp [List.Vector.get]

@[path, Fun, val]
private lemma Fun
  {n : ℕ}
-- given
  (i : Fin n) :
-- imply
  (Function.range n)[i] = i := by
-- proof
  simp [Function.range]


-- created on 2025-05-18
-- updated on 2026-11-29
