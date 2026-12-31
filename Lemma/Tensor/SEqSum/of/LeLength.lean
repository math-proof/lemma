import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Vector.FlattenCast.as.Flatten.of.Eq.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSum.eq.SumMapGet
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.SplitAt.as.VectorList.of.LeLength
import Lemma.Vector.Sum.eq.Head.of.Eq_1
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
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
      rw [EqDrop.LeLength (by grind)]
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
      rw [Sum.eq.Head.of.Eq_1 (by rw [EqDrop.LeLength (by grind)]; grind)]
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
  have single {β : Type _} [AddZeroClass β] {m : ℕ} (hm : m = 1) (v : Fin m → β) : (List.ofFn v).sum = v ⟨0, by omega⟩ := by
    subst m
    simp [List.ofFn_succ]
  have hd : s.drop d = [] := List.drop_eq_nil_of_le h
  apply SEq.of.SEqDataS.Eq.ndarray (EqEraseIdx.of.LeLength h)
  refine SEq.of.All_EqGetS.Eq.fun (congrArg List.prod (EqEraseIdx.of.LeLength h)) ?_
  intro i
  have cast_apply {m n : ℕ} (e : m = n) (v : Fin m → α) (j : Fin n) : cast (congrArg (fun k => Fin k → α) e) v j = v (j.cast e.symm) := by
    subst n
    rfl
  simp [NDArray.sum, Function.sumAxis]
  rw [cast_apply (by simp [hd, List.take_of_length_le h, List.eraseIdx_of_length_le h])]
  dsimp only [Function.flatten, Function.map]
  erw [single (by simp [hd])]
  apply congrArg X.data
  apply Fin.ext
  simp [Nat.mod_one, finProdFinEquiv, Fin.divNat, Fin.modNat, hd]


-- created on 2025-06-23
-- updated on 2026-12-29
