import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.FlattenCast.as.Flatten.of.Eq.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSum.eq.SumMapGet
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.SplitAt.as.VectorList.of.LeLength
import Lemma.Vector.Sum.eq.Head.of.Eq_1
import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
open Bool List Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.SEqSum.of.LeLength)
- [comm](?lemma=Tensor.SEq_Sum.of.LeLength)
- [cast](?lemma=Tensor.Sum.eq.Cast.of.LeLength)
-/
@[path, comm, cast]
private lemma main
  [AddZeroClass α]
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : Tensor α s) :
-- imply
  X.sum d ≃ X := by
-- proof
  unfold Tensor.sum
  apply SEq.of.SEqDataS.Eq
  ·
    rwa [EqEraseIdx.of.LeLength]
  ·
    have hd : d ≥ s.length := h
    have h_drop_prod : ((s.drop d).drop 1).prod = 1 := by
      rw [Drop.eq.Nil.of.LeLength (by grind)]
      simp
    apply SEqCast.of.SEq.Eq (by simp; grind)
    rw [SplitAt.eq.Cast_VectorList.of.LeLength hd]
    rw [MapCast.eq.Cast_Map.of.Eq (by simp [EqTake.of.LeLength hd])]
    rw [FlattenCast.eq.Cast_Flatten.of.Eq.Eq (by simp [EqTake.of.LeLength hd]) (by grind)]
    refine SEqCast.of.SEq.Eq (by simp [EqTake.of.LeLength hd]) ?_
    apply SEq.of.All_EqGetS.Eq.fin
    ·
      intro t
      have h_t := t.isLt
      rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨t, by grind⟩) (j := ⟨0, by grind⟩) (by grind)]
      simp
      rw [GetSum.eq.SumMapGet.fin]
      rw [Sum.eq.Head.of.Eq_1 (by rw [Drop.eq.Nil.of.LeLength (by grind)]; grind)]
      simp [GetElem.getElem]
      rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
      erw [GetMap.eq.UFnGet.fin]
      simp [List.Vector.get]
    ·
      rw [h_drop_prod]
      simp

@[path, comm, cast]
private lemma ndarray
  [AddZeroClass α]
  {d : ℕ}
-- given
  (h : s.length ≤ d)
  (X : NDArray α s) :
-- imply
  X.sum d ≃ X := by
-- proof
  unfold NDArray.sum
  rw [dite_eq_right (Nat.not_lt.mpr h)]
  apply SEq.of.SEqDataS.Eq.ndarray (EqEraseIdx.of.LeLength h)
  refine SEq.of.All_EqGetS.Eq.fun (congrArg List.prod (EqEraseIdx.of.LeLength h)) ?_
  intro i
  simp
  apply congrArg X.data
  ext
  rfl


-- created on 2025-06-23
-- updated on 2026-12-19
