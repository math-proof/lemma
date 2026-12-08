import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Int.Sub.eq.Add_Neg
import Instance.Data.Vector.Vector
open Int Vector


/--
attribute generated:
- [path](?lemma=Vector.GetSub.eq.SubGetS)
- [comm](?lemma=Vector.GetSub.eq.SubGetS)
- [fin](?lemma=Vector.GetSub.eq.SubGetS)
- [fin.comm](?lemma=Vector.GetSub.eq.SubGetS)
-/
@[path, comm, fin, fin.comm]
private lemma main
  [SubNegMonoid α]
-- given
  (a b : List.Vector α n)
  (i : Fin n) :
-- imply
  (a - b)[i] = a[i] - b[i] := by
-- proof
  rw [Sub.eq.Add_Neg]
  rw [GetAdd.eq.AddGetS]
  rw [GetNeg.eq.NegGet]
  rw [Sub.eq.Add_Neg]

@[path, comm, Fun, Fun.comm]
private lemma Fun
  [SubNegMonoid α]
-- given
  (a b : Fin n → α)
  (i : Fin n) :
-- imply
  (a - b)[i] = a[i] - b[i] := by
-- proof
  rfl


-- created on 2025-12-03
-- updated on 2026-11-29
