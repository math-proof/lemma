module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Vector.Basic
public import Instance.Data.Vector.Basic.Arithmetic
public import Instance.Data.Fin.Fun
public section


/--
attribute generated:
- [path](?lemma=Vector.GetInv.eq.InvGet)
- [comm](?lemma=Vector.GetInv.eq.InvGet)
- [fin](?lemma=Vector.GetInv.eq.InvGet)
- [fin.comm](?lemma=Vector.GetInv.eq.InvGet)
-/
@[path, comm, fin, fin.comm]
private lemma main
  [Inv α]
-- given
  (x : List.Vector α n)
  (i : Fin n) :
-- imply
  x⁻¹[i] = x[i]⁻¹ := by
-- proof
  simp [Inv.inv]

@[path, comm, Fun, Fun.comm]
private lemma Fun
  [Inv α]
-- given
  (x : Fin n → α)
  (i : Fin n) :
-- imply
  x⁻¹[i] = x[i]⁻¹ := by
-- proof
  simp [Inv.inv]


-- created on 2025-09-23
-- updated on 2026-11-29
