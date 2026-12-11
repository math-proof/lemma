import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.HEqual.FunctionFin.FunctionFin


@[path, fin, cast, cast.fin]
private lemma left
-- given
  (h_n : n = n')
  (h_m : m = m')
  (v : List.Vector (List.Vector α n) m)
  (i : Fin m) :
-- imply
  (cast (congrArg₂ (fun n => List.Vector (List.Vector α n)) h_n h_m) v)[i] ≃ v[i] := by
-- proof
  aesop

@[path]
private lemma Fun_left
-- given
  (h_n : n = n')
  (h_m : m = m')
  (v : Fin m → Fin n → α)
  (i : Fin m) :
-- imply
  (cast (congrArg₂ (fun n m => Fin m → Fin n → α) h_n h_m) v)[i.cast h_m] ＝ v[i] := by
-- proof
  cases h_n
  cases h_m
  exact ⟨rfl, HEq.rfl⟩

/--
attribute generated:
- [path](?lemma=Vector.GetCast.as.Get.of.Eq.Eq)
- [fin](?lemma=Vector.GetCast.as.Get.of.Eq.Eq.fin)
- [cast](?lemma=Vector.GetCast.eq.Cast_Get.of.Eq.Eq)
- [cast.fin](?lemma=Vector.GetCast.eq.Cast_Get.of.Eq.Eq.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
-- given
  (h_n : n = n')
  (h_m : m = m')
  (v : List.Vector (List.Vector α n) m)
  (i : Fin m') :
-- imply
  (cast (congrArg₂ (fun n => List.Vector (List.Vector α n)) h_n h_m) v)[i] ≃ v[i] := by
-- proof
  aesop

@[path]
private lemma Fun
-- given
  (h_n : n = n')
  (h_m : m = m')
  (v : Fin m → Fin n → α)
  (i : Fin m') :
-- imply
  (cast (congrArg₂ (fun n m => Fin m → Fin n → α) h_n h_m) v)[i] ＝ v[i.cast h_m.symm] := by
-- proof
  cases h_n
  cases h_m
  exact ⟨rfl, HEq.rfl⟩


-- created on 2026-04-25
-- updated on 2026-12-05
