import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Initialize.Tactic.Attr.Basic
import Instance.Data.Fin.Fun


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

@[path, Fun, cast, cast.Fun]
private lemma Fun_left
-- given
  (h_n : n = n')
  (h_m : m = m')
  (v : Fin m → Fin n → α)
  (i : Fin m) :
-- imply
  (cast (congrArg₂ (fun n m => Fin m → Fin n → α) h_n h_m) v)[i.cast h_m] ≃ v[i] := by
-- proof
  aesop

/--
attribute generated:
- [path](?lemma=Vector.GetCast.as.Get.of.Eq.Eq)
- [fin](?lemma=Vector.GetCast.as.Get.of.Eq.Eq)
- [cast](?lemma=Vector.GetCast.as.Get.of.Eq.Eq)
- [cast.fin](?lemma=Vector.GetCast.as.Get.of.Eq.Eq)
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

@[path, Fun, cast, cast.Fun]
private lemma Fun
-- given
  (h_n : n = n')
  (h_m : m = m')
  (v : Fin m → Fin n → α)
  (i : Fin m') :
-- imply
  (cast (congrArg₂ (fun n m => Fin m → Fin n → α) h_n h_m) v)[i] ≃ v[i.cast h_m.symm] := by
-- proof
  aesop


-- created on 2026-04-25
-- updated on 2026-11-29
