import Instance.Data.Tensor.Tensor
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetSplitAt_1.eq.GetUnflatten.of.Lt
import Lemma.Vector.EqUnflattenFlatten
import Lemma.Vector.GetMap.eq.UFnGet.of.Lt
import Lemma.Vector.EqGetIndices.of.Lt_Min
open Tensor Vector List Fin Set


/--
attribute generated:
- [path](?lemma=Tensor.GetGetSlice.eq.Get.of.Lt_Min)
- [fin](?lemma=Tensor.GetGetSlice.eq.Get.of.Lt_Min.fin)
-/
@[path, fin]
private lemma main
-- given
  (X : Tensor α (s₀ :: s))
  (h : i < n ⊓ s₀) :
-- imply
  have : i < (⟨0, n, 1⟩ : Slice).length s₀ := by simp_all [LengthSlice.eq.Min]
  X[:n][i] = X[i]'(by aesop) := by
-- proof
  unfold Tensor.getSlice
  simp
  simp [GetElem.getElem]
  rw [Tensor.get]
  rw [Tensor.toVector]
  simp [GetElem.getElem]
  simp [GetCast.eq.Get.of.Eq.fin]
  have h_s₀ : s₀ = X.length := by
    rw [Length.eq.Get_0.of.GtLength_0 (by simp)]
    simp
  apply Eq.of.EqDataS
  erw [GetMap.eq.UFnGet.fin]
  simp
  erw [GetSplitAt_1.eq.GetUnflatten.of.Lt.fin]
  erw [EqUnflattenFlatten]
  erw [GetMap.eq.UFnGet.of.Lt.fin]
  congr
  apply Eq.of.Val (b := ⟨i, by aesop⟩)
  simp
  rw [EqGetIndices.of.Lt_Min.fin]
  .
    rwa [← h_s₀]
  .
    simp only [LengthSlice.eq.Min]
    rwa [← h_s₀]

@[path]
private lemma ndarray
-- given
  (X : NDArray α (s₀ :: s))
  (h : i < n ⊓ s₀) :
-- imply
  have : i < (⟨0, n, 1⟩ : Slice).length s₀ := by simp_all [LengthSlice.eq.Min]
  X[:n][i] = X[i]'(by aesop) := by
-- proof
  simp only [List.tail_cons]
  apply congrArg NDArray.mk
  funext k
  unfold NDArray.getSlice
  simp only [List.tail_cons] at k ⊢
  simp only [NDArray.get]
  have hp : 0 < s.prod := by
    have := Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
    simpa using this
  have hk : k.val < s.prod := k.isLt
  have hdiv : (i * s.prod + k.val) / s.prod = i := by
    rw [Nat.mul_comm i s.prod, Nat.mul_add_div hp, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : (i * s.prod + k.val) % s.prod = k.val := by
    rw [Nat.mul_comm i s.prod, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  apply congrArg X.data
  apply Fin.ext
  simp only [hdiv, hmod]
  have hlen : X.length = s₀ := rfl
  have hiX : i < n ⊓ X.length := by rwa [hlen]
  have hidx := EqGetIndices.of.Lt_Min.fun (m := X.length) hiX
  change (Slice.indices ⟨0, n, 1⟩ X.length ⟨i, by simpa [LengthSlice.eq.Min, hlen] using h⟩).val = i at hidx
  rw [hidx]


-- created on 2025-08-04
-- updated on 2026-12-07
