import Lemma.Nat.EqMod_1'0
import Lemma.Tensor.DataCast.eq.Cast_Data.of.Eq
import Lemma.Tensor.EqGetUnsqueeze_0
import Lemma.Tensor.GetData.eq.GetDataGet.of.Lt
import Lemma.Tensor.GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0
import Lemma.Tensor.Mul.eq.Mul_GetData_0
import Lemma.Vector.EqGetReplicate
import Lemma.Vector.Mul.eq.Mul_Replicate
import Instance.Data.Tensor.Tensor
import Lemma.Nat.NotLt.is.Ge
import Lemma.List.Lt_LengthInsertIdxEraseIdx.GtLength
import Lemma.List.EqEraseIdx.LeLength
import Def.Tensor_EraseIdx.Tensor
open Bool Nat Tensor Vector


@[path]
private lemma main
  [Mul α]
-- given
  (A : Tensor α [n])
  (X : Tensor α ([n].eraseIdx 0)) :
-- imply
  let den : Tensor α [] := X
  A * X.keepdim = A * den := by
-- proof
  simp
  erw [Mul.eq.Mul_GetData_0]
  apply Eq.of.EqDataS
  rw [DataMul.eq.MulDataS]
  have h_rhs : (A * X.data[0]).data = A.data * List.Vector.replicate [n].prod X.data[0] := calc
    _ = A.data * X.data[0] := by simp [HMul.hMul]
    _ = A.data * List.Vector.replicate [n].prod X.data[0] := Mul.eq.Mul_Replicate (x := A.data) (a := X.data[0])
  erw [h_rhs]
  apply Eq.Eq.UFn _ (A.data * ·)
  ext i
  simp
  unfold Tensor.keepdim
  simp
  erw [DataCast.eq.Cast_Data.of.Eq (by simp)]
  erw [GetCast.eq.Get.of.Eq.fin (by simp)]
  erw [GetData.eq.GetDataGet.of.Lt.fin (by grind)]
  have := GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by simp) (by simp; omega) (X.unsqueeze 0) (i := i) (n := n)
  simp at this
  erw [this]
  simp [EqMod_1'0]
  have := EqGetUnsqueeze_0.fin X
  simp at this
  simp [this]
  erw [EqGetReplicate]
  rfl

@[path]
private lemma ndarray
  [Mul α]
-- given
  (A : NDArray α [n])
  (X : NDArray α ([n].eraseIdx 0)) :
-- imply
  let den : NDArray α [] := X
  A * X.keepdim = A * den := by
-- proof
  simp
  erw [Mul.eq.Mul_GetData_0.ndarray]
  have hkeep : ∀ i : Fin [n].prod,
      (NDArray.keepdim (s := [n]) (dim := 0) X).data i = X.data ⟨0, by simp⟩ := by
    intro i
    unfold NDArray.keepdim
    split_ifs with h
    ·
      have hcast {u v : List ℕ} (hs : u = v) (P : NDArray α u = NDArray α v)
        (X : NDArray α u) (j : Fin v.prod) :
        (cast P X).data j = X.data (Fin.cast (congrArg List.prod hs).symm j) := by
        rw [Subsingleton.elim P (congrArg (NDArray α) hs)]
        cases hs
        rfl
      have hcastF {u v : ℕ} (hs : u = v) (P : (Fin u → α) = (Fin v → α))
        (f : Fin u → α) (j : Fin v) :
        (cast P f) j = f (Fin.cast hs.symm j) := by
        rw [Subsingleton.elim P (congrArg (fun k => Fin k → α) hs)]
        cases hs
        rfl
      have hs : (((([n].eraseIdx 0).insertIdx 0 1).set 0
          ([n][0]'(by simp) * (([n].eraseIdx 0).insertIdx 0 1)[0]'(by simp)))) = [n] := by
        simp
      rw [hcast hs]
      simp only [NDArray.repeat, NDArray.unsqueeze, NDArray.reshape]
      have hs2 : (([1].take 0).prod * (n * ([1].drop 0).prod)) = ([1].set 0 (n * [1][0])).prod := by
        simp
      erw [hcastF hs2]
      simp only [Function.flatten, Function.repeat, Function.replicate, Function.splitAt,
        List.eraseIdx_zero, List.tail_cons, List.prod_nil, List.prod_cons, Nat.mod_one]
      simp
    · exact absurd h (by simp)
  apply congrArg NDArray.mk
  funext i
  simp only [HMul.hMul]
  rw [hkeep i]
  rfl


-- created on 2026-08-15
-- updated on 2026-12-20
