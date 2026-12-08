import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector


/--
attribute generated:
- [path](?lemma=Vector.Eq.is.All_EqGetS)
- [comm](?lemma=Vector.Eq.is.All_EqGetS)
- [mp](?lemma=Vector.Eq.is.All_EqGetS)
- [mpr](?lemma=Vector.Eq.is.All_EqGetS)
- [fin](?lemma=Vector.Eq.is.All_EqGetS)
- [fin.comm](?lemma=Vector.Eq.is.All_EqGetS)
- [fin.mp](?lemma=Vector.Eq.is.All_EqGetS)
- [fin.mpr](?lemma=Vector.Eq.is.All_EqGetS)
-/
@[path, comm, mp, mpr, fin, fin.comm, fin.mp, fin.mpr]
private lemma main
-- given
  (a b : List.Vector α n) :
-- imply
  a = b ↔ ∀ i : Fin n, a[i] = b[i] := by
-- proof
  aesop

@[path, comm, mp, mpr, Fun, Fun.comm, Fun.mp, Fun.mpr]
private lemma Fun
-- given
  (a b : Fin n → α) :
-- imply
  a = b ↔ ∀ i : Fin n, a[i] = b[i] := by
-- proof
  aesop


-- created on 2025-07-11
-- updated on 2026-11-29
