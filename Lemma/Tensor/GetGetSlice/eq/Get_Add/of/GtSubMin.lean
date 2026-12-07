import Instance.Data.Tensor.Tensor
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Vector.GetSplitAt_1.eq.GetUnflatten.of.Lt
import Lemma.Vector.EqUnflattenFlatten
import Lemma.Vector.GetMap.eq.UFnGet.of.Lt
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
open Tensor Vector List Nat Fin Set


/--
attribute generated:
- [path](?lemma=Tensor.GetGetSlice.eq.Get_Add.of.GtSubMin)
- [fin](?lemma=Tensor.GetGetSlice.eq.Get_Add.of.GtSubMin.fin)
-/
@[path, fin]
private lemma main
  {m n j i : ℕ}
-- given
  (h_i : i < n ⊓ m - j)
  (X : Tensor α (m :: s)) :
-- imply
  have : i < (⟨j, n, 1⟩ : Slice).length m := by simp_all [LengthSlice.eq.SubMin]
  X[j:n][i] = X[j + i]'(Lt.of.Lt_Min (LtAdd.of.Lt_Sub.left h_i)) := by
-- proof
  unfold Tensor.getSlice
  simp
  simp [GetElem.getElem]
  rw [Tensor.get]
  rw [Tensor.toVector]
  simp [GetElem.getElem]
  simp [GetCast.eq.Get.of.Eq.fin]
  have h_m : m = X.length := by
    rw [Length.eq.Get_0.of.GtLength_0 (by simp)]
    simp
  erw [GetMap.eq.UFnGet.fin]
  apply Eq.of.EqDataS
  simp
  erw [GetSplitAt_1.eq.GetUnflatten.of.Lt.fin]
  erw [EqUnflattenFlatten]
  erw [GetMap.eq.UFnGet.of.Lt.fin]
  congr
  apply Fin.Eq.of.Val (b := ⟨j + i, by grind⟩)
  simp
  have h_idx := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0 (a := (j : ℤ)) (b := (n : ℤ)) (d := 1) (N := X.length) (by decide) ⟨i, by simpa [← h_m, LengthSlice.eq.SubMin]⟩
  simp [EqAdd_Mul_DivSub1Sign_2] at h_idx
  simpa [GetElem.getElem] using h_idx

@[path]
private lemma ndarray
  {m n j i : ℕ}
-- given
  (h_i : i < n ⊓ m - j)
  (X : NDArray α (m :: s)) :
-- imply
  have : i < (⟨j, n, 1⟩ : Slice).length m := by simp_all [LengthSlice.eq.SubMin]
  X[j:n][i] = X[j + i]'(Lt.of.Lt_Min (LtAdd.of.Lt_Sub.left h_i)) := by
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
  have h_m : m = X.length := rfl
  have hi_len : i < (⟨j, n, 1⟩ : Slice).length X.length := by
    simpa [LengthSlice.eq.SubMin, ← h_m] using h_i
  have h_idx := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun
    (a := (j : ℤ)) (b := (n : ℤ)) (d := 1) (N := X.length) (by decide)
    ⟨i, hi_len⟩
  simp [EqAdd_Mul_DivSub1Sign_2] at h_idx
  rw [h_idx]


-- created on 2026-08-11
-- updated on 2026-12-07
