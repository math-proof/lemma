import Instance.Data.Fin.Exp
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Functions
open Exp


/--
attribute generated:
- [path](?lemma=Vector.GetExp.eq.ExpGet)
- [fin](?lemma=Vector.GetExp.eq.ExpGet)
- [comm](?lemma=Vector.GetExp.eq.ExpGet)
- [fin.comm](?lemma=Vector.GetExp.eq.ExpGet)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [Exp α]
-- given
  (x : List.Vector α n)
  (i : Fin n) :
-- imply
  (exp x)[i] = exp x[i] := by
-- proof
  simp [Exp.exp]

@[path, Fun, comm, Fun.comm]
private lemma Fun
  [Exp α]
-- given
  (x : Fin n → α)
  (i : Fin n) :
-- imply
  (exp x)[i] = exp x[i] := by
-- proof
  rfl


-- created on 2025-10-08
-- updated on 2026-11-29
