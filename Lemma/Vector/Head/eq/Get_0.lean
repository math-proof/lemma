import Def.Data.Vector.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Vector.Head.eq.Get_0)
- [comm](?lemma=Vector.Head.eq.Get_0)
- [fin](?lemma=Vector.Head.eq.Get_0)
- [fin.comm](?lemma=Vector.Head.eq.Get_0)
-/
@[path, comm, fin, fin.comm]
private lemma main
  {n : ℕ}
-- given
  (v : List.Vector α n.succ) :
-- imply
  v.head = v[0] := by
-- proof
  simp [GetElem.getElem]

@[path, comm, Fun, Fun.comm]
private lemma Fun
  {n : ℕ}
-- given
  (v : Fin n.succ → α) :
-- imply
  v.head = v[0] := by
-- proof
  simp [Function.head]


-- created on 2025-07-11
-- updated on 2026-11-29
