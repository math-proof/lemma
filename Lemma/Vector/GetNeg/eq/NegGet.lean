module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Vector.Basic
public import Instance.Data.Vector.Basic.Arithmetic
public import Instance.Data.Fin.Fun
public section


/--
attribute generated:
- [path](?lemma=Vector.GetNeg.eq.NegGet)
- [comm](?lemma=Vector.GetNeg.eq.NegGet)
- [fin](?lemma=Vector.GetNeg.eq.NegGet)
- [fin.comm](?lemma=Vector.GetNeg.eq.NegGet)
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

@[path, comm, Fun, Fun.comm]
private lemma Fun
  [Neg α]
-- given
  (x : Fin n → α)
  (i : Fin n) :
-- imply
  (-x)[i] = -x[i] := by
-- proof
  rfl


-- created on 2025-10-04
-- updated on 2026-11-29
