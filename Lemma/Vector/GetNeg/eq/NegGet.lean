module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Vector.Basic
public import Instance.Data.Vector.Basic.Arithmetic
public section


/--
| attributes | lemma |
| :---: | :---: |
| path | [Vector.GetNeg.eq.NegGet](?lemma=Vector.GetNeg.eq.NegGet) |
| comm | [Vector.NegGet.eq.GetNeg](?lemma=Vector.GetNeg.eq.NegGet) |
| fin | [Vector.GetNeg.eq.NegGet.fin](?lemma=Vector.GetNeg.eq.NegGet) |
| fin.comm | [Vector.NegGet.eq.GetNeg.fin](?lemma=Vector.GetNeg.eq.NegGet) |
-/
@[path, comm, fin, fin.comm]
private lemma main
  [Neg α]
-- given
  (x : List.Vector α n)
  (i : Fin n) :
-- imply
  (-x)[i] = -x[i] := by
-- proof
  simp [Neg.neg]


-- created on 2025-10-04
-- updated on 2026-11-29
