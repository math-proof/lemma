module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Vector.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Instance.Data.Vector.Basic.Arithmetic
public import Lemma.Vector.Div.eq.Map₂
open Vector
public section


/--
attribute generated:
- [path](?lemma=Vector.GetDiv.eq.DivGetS)
- [fin](?lemma=Vector.GetDiv.eq.DivGetS)
-/
@[path, fin]
private lemma main
  [Div α]
-- given
  (a b : List.Vector α n)
  (i : Fin n) :
-- imply
  (a / b)[i] = a[i] / b[i] := by
-- proof
  simp [GetElem.getElem]
  rw [Div.eq.Map₂]
  rw [List.Vector.get_map₂]

@[path, Fun]
private lemma Fun
  [Div α]
-- given
  (a b : Fin n → α)
  (i : Fin n) :
-- imply
  (a / b)[i] = a[i] / b[i] := by
-- proof
  rfl


-- created on 2025-09-23
-- updated on 2026-11-29
