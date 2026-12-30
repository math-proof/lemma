import Lemma.Tensor.HeadDataSum.eq.SumData
open Tensor Vector


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α [n]) :
-- imply
  X.sum = ⟨[X.data.sum], by simp⟩ := by
-- proof
  let ⟨X⟩ := X
  apply Eq.of.EqDataS
  erw [DataSum_0.eq.SumSplitAtData]
  simp
  ext i
  fin_cases i
  have := GetSum.eq.SumMapGet.fin (X.splitAt 1) ⟨0, by simp⟩
  simp at this
  conv_lhs => simp [this]
  apply congrArg
  ext i
  erw [GetMap.eq.UFnGet.fin]
  erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  simp

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α [n]) :
-- imply
  X.sum = ⟨fun _ => (List.ofFn X.data).sum⟩ := by
-- proof
  apply congrArg NDArray.mk
  funext i
  fin_cases i
  exact HeadDataSum.eq.SumData.ndarray X


-- created on 2025-10-11
-- updated on 2026-12-29
