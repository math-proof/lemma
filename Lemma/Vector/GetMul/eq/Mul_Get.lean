import Instance.Data.Fin.Arithmetic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector


/--
attribute generated:
- [path](?lemma=Vector.GetMul.eq.Mul_Get)
- [fin](?lemma=Vector.GetMul.eq.Mul_Get)
-/
@[path, fin]
private lemma main
  [Mul α]
-- given
  (a : α)
  (x : List.Vector α n)
  (i : Fin n) :
-- imply
  (a * x)[i] = a * x[i] := by
-- proof
  simp [HMul.hMul]

@[path, Fun]
private lemma Fun
  [Mul α]
-- given
  (a : α)
  (x : Fin n → α)
  (i : Fin n) :
-- imply
  (a * x)[i] = a * x[i] := by
-- proof
  rfl


-- created on 2026-01-06
-- updated on 2026-11-29
