import Instance.Data.Fin.Arithmetic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Basic.Arithmetic
import Theorem.Data.Vector.Basic


/--
attribute generated:
- [path](?lemma=Vector.GetPow.eq.PowGetS)
- [fin](?lemma=Vector.GetPow.eq.PowGetS)
-/
@[path, fin]
private lemma main
  [HPow α β α]
-- given
  (a : List.Vector α n)
  (b : List.Vector β n)
  (i : Fin n) :
-- imply
  (a ^ b)[i] = a[i] ^ b[i] := by
-- proof
  simp [HPow.hPow, GetElem.getElem]

@[path, Fun]
private lemma Fun
  [HPow α β α]
-- given
  (a : Fin n → α)
  (b : Fin n → β)
  (i : Fin n) :
-- imply
  (a ^ b)[i] = a[i] ^ b[i] := by
-- proof
  rfl


-- created on 2026-08-23
-- updated on 2026-11-29
