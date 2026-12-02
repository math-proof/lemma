import Lemma.Vector.EqGetMapRange
import Lemma.Vector.GetCast.eq.Get.of.Eq
open Vector


@[path]
private lemma main
-- given
  (h : n = n')
  (f : Fin n → α)
  (i : Fin n) :
-- imply
  (cast (congrArg (List.Vector α) h) ((List.Vector.range n).map f))[i] = f i := by
-- proof
  simp [GetElem.getElem]
  let v := (List.Vector.range n).map f
  have h_v : v = (List.Vector.range n).map f := rfl
  rw [← h_v]
  rw [GetCast.eq.Get.of.Eq.fin h]
  rw [EqGetMapRange.fin]

@[path]
private lemma Fun
-- given
  (h : n = n')
  (f : Fin n → α)
  (i : Fin n) :
-- imply
  (cast (congrArg (fun n => Fin n → α) h) ((Function.range n).map f))[i] = f[i] := by
-- proof
  aesop


-- created on 2025-07-06
-- updated on 2026-12-02
