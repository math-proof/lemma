import Lemma.Bool.SEq.of.SEq.SEq
import Lemma.Vector.EqGetMapRange
import Lemma.Tensor.GetCast.as.Get.of.Eq
import Lemma.Bool.SEq.is.Eq
open Tensor Vector Bool


@[path]
private lemma main
-- given
  (h : s = s')
  (f : Fin n → Tensor α s)
  (i : Fin n) :
-- imply
  (cast (congrArg (fun s ↦ List.Vector (Tensor α s) n) h) ((List.Vector.range n).map f))[i] ≃ f[i] := by
-- proof
  let v := (List.Vector.range n).map f
  have h_v : v = (List.Vector.range n).map f := rfl
  rw [← h_v]
  have := GetCast.as.Get.of.Eq h v i
  apply SEq.of.SEq.SEq this
  apply SEq.of.Eq
  rw [EqGetMapRange]
  rfl

@[path]
private lemma ndarray
-- given
  (h : s = s')
  (f : Fin n → NDArray α s)
  (i : Fin n) :
-- imply
  (cast (congrArg (fun s => Fin n → NDArray α s) h) f) i ≃ f[i] :=
-- proof
  GetCast.as.Get.of.Eq.ndarray h f i


-- created on 2025-06-29
-- updated on 2026-12-12
