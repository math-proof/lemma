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
  funext i
  simp
  intro h
  rfl


-- created on 2025-09-04
-- updated on 2026-12-14
