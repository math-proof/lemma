import Lemma.Tensor.GetSelect_1.as.Get.of.Lt.GtGet_0.GtLength_0
import Lemma.Tensor.Sum.eq.SumStack_Select
import Lemma.Tensor.Sum_0.eq.SumStack_Get
import Lemma.Tensor.Sum_Sum
open Bool Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sum_Sum_0'0.as.Sum_Sum_1'0)
- [cast](?lemma=Tensor.Sum_Sum_0'0.eq.Cast_Sum_Sum_1'0)
- [comm](?lemma=Tensor.Sum_Sum_1'0.as.Sum_Sum_0'0)
-/
@[path, cast, comm]
private lemma main
  [AddCommMonoid α]
-- given
  (h : s.length > 1)
  (X : Tensor α s) :
-- imply
  (X.sum 0).sum 0 ≃ (X.sum 1).sum 0 := by
-- proof
  match s with
  | [] =>
    simp at h
  | [m] =>
    simp at h
  | m :: n :: s =>
    rw [Sum_0.eq.SumStack_Get]
    erw [Sum_0.eq.SumStack_Get]
    conv_rhs => erw [Sum_0.eq.SumStack_Get]
    erw [Sum.eq.SumStack_Select X ⟨1, by grind⟩]
    simp only [GetElem.getElem]
    have sum_congr {r : ℕ} {f g : Fin r → Tensor α s} (hfg : ∀ i, f i = g i) :
      ∑ i < r, f i = ∑ i < r, g i := congrArg (fun u : Fin r → Tensor α s => ∑ i < r, u i) (funext hfg)
    have h_all (j : Fin m) := GetSumStack.eq.SumStack_Get.of.GtLength_0 (s := m :: s) (by simp)
      (fun k : Fin n => X.select ⟨1, by simp⟩ k) j
    have h_sum := sum_congr h_all
    have h_sum := SEq.of.Eq h_sum
    symm
    apply h_sum.trans
    have h_all (j : Fin n) := GetSumStack.eq.SumStack_Get.of.GtLength_0 (s := n :: s) (by simp)
      (fun i : Fin m => X.get i) j
    have h_sum := sum_congr h_all
    have h_sum := SEq.of.Eq h_sum
    symm
    apply h_sum.trans
    erw [@Tensor.Sum_Sum.comm]
    apply SEq.of.Eq
    apply sum_congr
    intro i
    apply sum_congr
    intro j
    erw [GetSelect_1.eq.Cast_Get.of.Lt.GtGet_0.GtLength_0 (by grind) (by grind) (by grind)]
    apply Eq_Cast.of.SEq
    rfl

@[path, cast, comm]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (h : s.length > 1)
  (X : NDArray α s) :
-- imply
  (X.sum 0).sum 0 ≃ (X.sum 1).sum 0 := by
-- proof
  match s with
  | [] =>
    simp at h
  | [m] =>
    simp at h
  | m :: n :: s =>
    rw [Sum_0.eq.SumStack_Get.ndarray]
    erw [Sum_0.eq.SumStack_Get.ndarray]
    conv_rhs => erw [Sum_0.eq.SumStack_Get.ndarray]
    erw [Sum.eq.SumStack_Select.ndarray X ⟨1, by grind⟩]
    simp only [GetElem.getElem]
    have sum_congr {r : ℕ} {f g : Fin r → NDArray α s} (hfg : ∀ i, f i = g i) :
      ([i : r] f i).sum 0 = ([i : r] g i).sum 0 :=
      congrArg (fun u : Fin r → NDArray α s => ([i : r] u i).sum 0) (funext hfg)
    have h_all (j : Fin m) := GetSumStack.eq.SumStack_Get.of.GtLength_0.ndarray (s := m :: s) (by simp)
      (fun k : Fin n => X.select ⟨1, by simp⟩ k) j
    have h_sum := sum_congr h_all
    have h_sum := SEq.of.Eq h_sum
    symm
    apply h_sum.trans
    have h_all (j : Fin n) := GetSumStack.eq.SumStack_Get.of.GtLength_0.ndarray (s := n :: s) (by simp)
      (fun i : Fin m => X.get i) j
    have h_sum := sum_congr h_all
    have h_sum := SEq.of.Eq h_sum
    symm
    apply h_sum.trans
    erw [@Tensor.Sum_Sum.ndarray_Comm]
    apply SEq.of.Eq
    apply sum_congr
    intro i
    apply sum_congr
    intro j
    erw [GetSelect_1.eq.Cast_Get.of.Lt.GtGet_0.GtLength_0.ndarray (by grind) (by grind) (by grind)]
    apply Eq_Cast.of.SEq
    rfl


-- created on 2026-07-22
-- updated on 2026-12-30
