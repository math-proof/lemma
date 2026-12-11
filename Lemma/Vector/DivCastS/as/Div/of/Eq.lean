import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.GetDiv.eq.DivGetS
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


/--
attribute generated:
- [path](?lemma=Vector.DivCastS.as.Div.of.Eq)
- [cast](?lemma=Vector.DivCastS.eq.Cast_Div.of.Eq)
-/
@[path, cast]
private lemma main
  [Div α]
-- given
  (h : n = n')
  (a b : List.Vector α n) :
-- imply
  have h := (congrArg (List.Vector α) h)
  cast h a / cast h b ≃ a / b := by
-- proof
  intro h
  apply Vector.SEq.of.All_EqGetS.Eq.fin (by aesop)
  intro i
  rw [GetDiv.eq.DivGetS.fin]
  repeat rw [GetCast.eq.Get.of.Eq.fin (by assumption)]
  rw [GetDiv.eq.DivGetS.fin]

@[path]
private lemma Fun
  [Div α]
-- given
  (h : n = n')
  (a b : Fin n → α) :
-- imply
  have h := (congrArg (fun n => Fin n → α) h)
  cast h a / cast h b ＝ a / b := by
-- proof
  intro h
  apply Vector.SEq.of.All_EqGetS.Eq.fun (by aesop)
  intro i
  rw [GetDiv.eq.DivGetS.fun]
  repeat rw [GetCast.eq.Get.of.Eq.fun (by assumption)]
  rw [GetDiv.eq.DivGetS.fun]


-- created on 2025-10-08
-- updated on 2026-12-01
