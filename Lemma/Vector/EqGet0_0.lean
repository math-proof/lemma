module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Vector.Basic
public import Instance.Data.Vector.Basic.Arithmetic
public section


/--
| attributes | lemma |
| :---: | :---: |
| path | [Vector.EqGet0_0](?lemma=Vector.EqGet0_0) |
| val | [Vector.EqGet0_0.val](?lemma=Vector.EqGet0_0) |
| fin | [Vector.EqGet0_0.fin](?lemma=Vector.EqGet0_0) |
| subst 0 | [Vector.EqGet0_0.of.Eq_0](?lemma=Vector.EqGet0_0) |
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


-- created on 2025-09-04
-- updated on 2026-11-29
