import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Vector


/--
attribute generated:
- [path](?lemma=Vector.MapCast.as.Map.of.Eq)
- [comm 1](?lemma=Vector.Map.as.MapCast.of.Eq)
- [cast](?lemma=Vector.MapCast.eq.Cast_Map.of.Eq)
-/
@[path, comm 1, cast]
private lemma main
-- given
  (h : n = n')
  (v : List.Vector α n)
  (f : α → β) :
-- imply
  (cast (congrArg (List.Vector α) h) v).map f ≃ v.map f := by
-- proof
  symm
  apply SEq.of.All_EqGetS.Eq.fin h
  simp [GetCast.eq.Get.of.Eq.fin h]

@[path, cast]
private lemma Fun
  {α : Type u}
-- given
  (h : n = n')
  (v : Fin n → α)
  (f : α → β) :
-- imply
  SEq (Vector := fun k => Fin k → β) ((cast (congrArg (fun n => Fin n → α) h) v).map f) (v.map f) := by
-- proof
  cases h
  simp [SEq]


-- created on 2025-11-11
-- updated on 2026-12-12
