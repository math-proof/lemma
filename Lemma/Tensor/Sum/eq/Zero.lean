import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
open Tensor Vector


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α (0 :: s)) :
-- imply
  X.sum 0 = 0 := by
-- proof
  apply Eq.of.EqDataS
  rw [DataSum_0.eq.SumSplitAtData]
  simp [EqData0'0]
  apply Eq.of.All_EqGetS
  intro i
  simp
  rfl

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α (0 :: s)) :
-- imply
  X.sum 0 = 0 := by
-- proof
  apply congrArg NDArray.mk
  change (X.sum 0).data = 0
  rw [DataSum_0.eq.SumSplitAtData.ndarray]
  have h : List.ofFn (Function.splitAt X.data 1) = [] := by
    apply List.length_eq_zero_iff.mp
    erw [List.length_ofFn]
    simp
  rw [h, List.sum_nil]
  rfl


-- created on 2025-09-04
-- updated on 2026-12-29
