import Instance.Data.Fin.Arithmetic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Basic.Arithmetic
import Theorem.Data.Vector.Basic


/--
attribute generated:
- [path](?lemma=Vector.Lt.is.All_Lt)
- [comm](?lemma=Vector.Lt.is.All_Lt)
- [mp](?lemma=Vector.Lt.is.All_Lt)
- [mpr](?lemma=Vector.Lt.is.All_Lt)
-/
@[path, comm, mp, mpr]
private lemma main
  [LT α]
-- given
  (a b : List.Vector α n) :
-- imply
  a < b ↔ ∀ i : Fin n, a[i] < b[i] := by
-- proof
  rfl

@[path, comm, Fun, mp, mpr]
private lemma Fun
  [LT α]
-- given
  (a b : Fin n → α) :
-- imply
  a < b ↔ ∀ i : Fin n, a[i] < b[i] := by
-- proof
  rfl


-- created on 2026-07-27
-- updated on 2026-11-29
