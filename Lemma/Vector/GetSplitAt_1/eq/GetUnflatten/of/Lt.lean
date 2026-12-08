import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Vector.GetSplitAt_1.eq.GetUnflatten
open Vector


/--
attribute generated:
- [path](?lemma=Vector.GetSplitAt_1.eq.GetUnflatten.of.Lt)
- [comm](?lemma=Vector.GetSplitAt_1.eq.GetUnflatten.of.Lt)
- [fin](?lemma=Vector.GetSplitAt_1.eq.GetUnflatten.of.Lt)
- [fin.comm](?lemma=Vector.GetSplitAt_1.eq.GetUnflatten.of.Lt)
-/
@[path, comm, fin, fin.comm]
private lemma main
-- given
  (h : i < n)
  (v : List.Vector α (n :: s).prod) :
-- imply
  (v.splitAt 1)[i]'(by simp_all) = v.unflatten[i] := by
-- proof
  have := GetSplitAt_1.eq.GetUnflatten v ⟨i, h⟩
  aesop

@[path, comm, Fun, Fun.comm]
private lemma Fun
-- given
  (h : i < n)
  (v : Fin (n :: s).prod → α) :
-- imply
  (v.splitAt 1)[i]'(by simp_all) = v.unflatten[i] := by
-- proof
  funext j
  rw [GetElem.fin_apply _ i h]
  unfold Function.splitAt Function.unflatten finProdFinEquiv
  dsimp
  apply congrArg v
  apply Fin.ext
  simp [List.drop_succ_cons, List.drop_zero, List.prod]


-- created on 2025-07-16
-- updated on 2026-11-30
