module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Vector.Basic
public import Instance.Data.Vector.Basic.Arithmetic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public section


/--
attribute generated:
- [path](?lemma=Vector.GetAdd.eq.AddGetS)
- [fin](?lemma=Vector.GetAdd.eq.AddGetS)
-/
@[path, fin]
private lemma main
  [Add α]
-- given
  (a b : List.Vector α n)
  (i : Fin n) :
-- imply
  (a + b)[i] = a[i] + b[i] := by
-- proof
  conv in a + b =>
    simp [HAdd.hAdd]
  simp [Add.add]
  simp [GetElem.getElem]

@[path, Fun]
private lemma Fun
  [Add α]
-- given
  (a b : Fin n → α)
  (i : Fin n) :
-- imply
  (a + b)[i] = a[i] + b[i] := by
-- proof
  rfl


-- created on 2025-07-14
-- updated on 2026-11-29
