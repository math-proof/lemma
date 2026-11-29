module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Vector.Basic
public import Instance.Data.Vector.Basic.Arithmetic
public section


/--
attribute generated:
- [path](?lemma=List.EqGet__1)
- [fin](?lemma=List.EqGet__1)
- [subst 1](?lemma=List.EqGet__1)
-/
@[path, fin, subst 1]
private lemma main
  [One α]
-- given
  (i : Fin n) :
-- imply
  (1 : List.Vector α n)[i] = 1 := by
-- proof
  simp [GetElem.getElem]
  erw [List.Vector.get_replicate]


-- created on 2025-09-23
-- updated on 2026-11-29
