import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
import Lemma.Vector.HeadMap.eq.UFnHead
open Bool Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.DataSum_0.as.SumSplitAtData)
- [comm](?lemma=Tensor.SumSplitAtData.as.DataSum_0)
- [cast](?lemma=Tensor.DataSum_0.eq.Cast_SumSplitAtData)
-/
@[path, comm, cast]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α s) :
-- imply
  (X.sum 0).data ≃ (X.data.splitAt 1).sum := by
-- proof
  match s with
  | .nil =>
    unfold Tensor.sum
    simp
    apply SEqCast.of.SEq.Eq (by simp)
    apply SEq.of.All_EqGetS.Eq.fin
    ·
      intro t
      have h_t := t.isLt
      conv_rhs at h_t => simp
      fin_cases t
      simp
      erw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨0, by grind⟩) (j := ⟨0, by grind⟩) (by grind)]
      simp
      congr
      erw [HeadMap.eq.UFnHead]
      erw [EqHeadSplitAt_0]
      rfl
    ·
      simp
  | s₀ :: s =>
    rw [DataSum_0.eq.SumSplitAtData]
    rfl

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α s) :
-- imply
  Function.SEq (X.sum 0).data
    (List.ofFn (Function.splitAt X.data 1)).sum := by
-- proof
  cases s with
  | nil =>
    refine ⟨rfl, heq_of_eq ?_⟩
    funext i
    fin_cases i
    rfl
  | cons n s =>
    exact ⟨rfl, heq_of_eq (DataSum_0.eq.SumSplitAtData.ndarray X)⟩


-- created on 2026-07-22
-- updated on 2026-12-29
