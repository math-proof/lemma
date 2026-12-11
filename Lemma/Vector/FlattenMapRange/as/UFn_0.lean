import Lemma.Bool.SEq.is.EqCast.of.Eq
import Lemma.Nat.Eq_0.of.Lt_1
import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.EqFlattenMapRange.of.All_EqGetUnflatten
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open Nat Vector Fin Bool


/--
attribute generated:
- [path](?lemma=Vector.FlattenMapRange.as.UFn_0)
- [cast](?lemma=Vector.FlattenMapRange.eq.Cast_UFn_0)
-/
@[path, cast]
private lemma main
  (u : Fin 1 → List.Vector α n) :
-- imply
  ((List.Vector.range 1).map fun i => u i).flatten ≃ u 0 := by
-- proof
  apply SEq.of.Eq_Cast.Eq (h := by simp)
  apply EqFlattenMapRange.of.All_EqGetUnflatten
  intro t
  have h_t := t.isLt
  have h_t := Eq_0.of.Lt_1 h_t
  have h_t := Eq_Fin.of.EqVal h_t
  simp [h_t]
  apply Eq.of.All_EqGetS
  intro i
  simp only [GetElem.getElem]
  rw [GetUnflatten.eq.Get_AddMul.fin]
  simp [GetCast.eq.Get.of.Eq.fin]

/-- The function view of `FlattenMapRange`: flattening the mapped range reads the matrix at its
first row. -/
@[path]
private lemma Fun
-- given
  (u : Fin 1 → Fin n → α) :
-- imply
  Function.flatten (Function.map (Function.range 1) u) ＝ u[0] := by
-- proof
  apply SEq.of.All_EqGetS.Eq.fun (h_n := by simp)
  intro i
  have hi : (i : ℕ) < n := by
    have := i.isLt
    simpa using this
  show Function.flatten (Function.map (Function.range 1) u) i = u[0] ⟨(i : ℕ), hi⟩
  unfold Function.flatten Function.map Function.range
  rw [show (finProdFinEquiv.symm i).1 = 0 by ext; simp]
  apply congrArg u[0]
  apply Fin.ext
  simp [Nat.mod_eq_of_lt hi]


-- created on 2025-11-11
-- updated on 2026-12-09
