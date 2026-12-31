import Lemma.Tensor.SEqSumS.of.SEq.Eq
import Lemma.Vector.Eq.SEq.SEq
import Lemma.List.EraseIdxPermute.eq.EraseIdx.of.Ge
import Lemma.List.GetPermute.eq.Get.of.Ge
import Lemma.Tensor.SEq1S.of.Eq
import Lemma.Tensor.Softmax.as.PermuteSoftmaxPermute.of.LtAdd_1Length
import Lemma.Tensor.SumPermute.as.PermuteSum.of.Ge
import Lemma.Tensor.SumSoftmax.eq.One.of.Get_SubLength_1.gt.Zero.GtLength_0
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.ListNat.Type
import Def.ListNat.ListNat.ListNat
import Def.FunctionFinMul.FunctionFin_Function
import Def.FunctionFin_Function.FunctionFin_Function
import Instance.Data.Int.Integers
import Init.Data.List.Nat.Prod
import Lemma.Nat.LtMod.of.Gt_0
open Bool List Nat Tensor Fin Vector

@[path]
private lemma main
  [ExpPos α] [IsOrderedCancelAddMonoid α]
  {i : Fin s.length}
-- given
  (h : s[i] > 0)
  (X : Tensor α s) :
-- imply
  (X.softmax i).sum i = 1 := by
-- proof
  if h_i : i = s.length - 1 then
    have h_pos := Gt_0 i
    have h_i : i = ⟨s.length - 1, by simp [h_pos]⟩ := Eq_Fin.of.EqVal h_i
    subst h_i
    simp
    apply SumSoftmax.eq.One.of.Get_SubLength_1.gt.Zero.GtLength_0 h_pos h
  else
    have := Softmax.as.PermuteSoftmaxPermute.of.LtAdd_1Length (i := i) (by omega) X
    have := SEqSumS.of.SEq this i
    apply Eq.SEq.SEq this
    simp
    have := SumPermute.as.PermuteSum.of.Ge (i := ⟨s.length - 1, by simp; grind⟩) (d := s.length - 1 - i) (by simp) ((X.permute i ↑(s.length - 1 - i)).softmax (s.length - 1))
    simp at this
    rw [EqSub_Sub.of.Ge (by omega)] at this
    apply this.trans
    have h_sum : ((X.permute i ↑(s.length - 1 - i)).softmax (s.length - 1)).sum (s.length - 1) ≃ ((X.permute i ↑(s.length - 1 - i)).softmax (s.length - 1)).sum := SEqSumS.of.SEq.Eq (by simp) (by rfl)
    apply h_sum.trans
    have := GetPermute.eq.Get.of.Ge (s := s) (i := i) (j := ⟨s.length - 1, by grind⟩) (Le_Sub_1 i)
    simp at this
    have := SumSoftmax.eq.One.of.Get_SubLength_1.gt.Zero.GtLength_0 (by simp; omega) (by simpa [this]) (X.permute i ↑(s.length - 1 - ↑i))
    simp at this
    rw [this]
    apply SEq1S.of.Eq
    simp
    apply EraseIdxPermute.eq.EraseIdx.of.Ge (j := ⟨s.length - 1, by grind⟩)
    apply Le_Sub_1

@[path]
private lemma ndarray
  [ExpPos α] [IsOrderedCancelAddMonoid α]
  {i : Fin s.length}
-- given
  (h : s[i] > 0)
  (X : NDArray α s) :
-- imply
  (X.softmax i).sum i = 1 := by
-- proof
  if h_i : i = s.length - 1 then
    have h_pos := Gt_0 i
    have h_i : i = ⟨s.length - 1, by simp [h_pos]⟩ := Eq_Fin.of.EqVal h_i
    subst h_i
    simp
    apply SumSoftmax.eq.One.of.Get_SubLength_1.gt.Zero.GtLength_0.ndarray h_pos h
  else
    have := Softmax.as.PermuteSoftmaxPermute.of.LtAdd_1Length.ndarray (i := i) (by omega) X
    have := SEqSumS.of.SEq.ndarray this i
    apply Eq.SEq.SEq this
    simp
    have := SumPermute.as.PermuteSum.of.Ge.ndarray (i := ⟨s.length - 1, by simp; grind⟩) (d := s.length - 1 - i) (by simp) ((X.permute i ↑(s.length - 1 - i)).softmax (s.length - 1))
    simp at this
    rw [EqSub_Sub.of.Ge (by omega)] at this
    apply this.trans
    apply (show ((X.permute i ↑(s.length - 1 - i)).softmax (s.length - 1)).sum (s.length - 1) ≃ ((X.permute i ↑(s.length - 1 - i)).softmax (s.length - 1)).sum from SEqSumS.of.SEq.Eq.ndarray (by simp) (by constructor <;> rfl)).trans
    have := GetPermute.eq.Get.of.Ge (s := s) (i := i) (j := ⟨s.length - 1, by grind⟩) (Le_Sub_1 i)
    simp at this
    have := SumSoftmax.eq.One.of.Get_SubLength_1.gt.Zero.GtLength_0.ndarray (by simp; omega) (by simpa [this]) (X.permute i ↑(s.length - 1 - ↑i))
    simp at this
    rw [this]
    apply SEq1S.of.Eq.ndarray
    simp
    apply EraseIdxPermute.eq.EraseIdx.of.Ge (j := ⟨s.length - 1, by grind⟩)
    apply Le_Sub_1


-- created on 2025-10-03
-- updated on 2027-01-01
