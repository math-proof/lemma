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
- [path](?lemma=Vector.EqGet0_0)
- [val](?lemma=Vector.EqGet0_0)
- [fin](?lemma=Vector.EqGet0_0)
- [subst 0](?lemma=Vector.EqGet0_0)
-/
@[path, val, fin, subst 0]
private lemma main
  [Zero α]
-- given
  (i : Fin n) :
-- imply
  (0 : List.Vector α n)[i] = 0 := by
-- proof
  simp [GetElem.getElem]
  erw [List.Vector.get_replicate]

@[path, val, Fun, subst 0]
private lemma Fun
  [Zero α]
-- given
  (i : Fin n) :
-- imply
  (0 : Fin n → α)[i] = 0 := by
-- proof
  rfl


-- created on 2025-09-04
-- updated on 2026-11-29
