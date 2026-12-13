import Lemma.Tensor.LengthCast.eq.Length.of.Eq
import Lemma.Tensor.LengthMul.eq.Length.of.GtLength_0
import Lemma.Tensor.LengthRepeat.eq.Length.of.GtVal_0
import Lemma.Tensor.LengthSum.eq.Length.of.Gt_0.GtLength
import Lemma.Tensor.LengthUnsqueeze.eq.Length.of.Gt_0
open List Tensor


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α (bz ++ [m, k]))
  (Y : Tensor α (bz ++ [k, n])) :
-- imply
  (X.bmm Y).length = X.length := by
-- proof
  unfold Tensor.bmm
  rw [LengthCast.eq.Length.of.Eq (by simp [EraseIdxAppend.eq.Append_EraseIdx])]
  rw [LengthSum.eq.Length.of.Gt_0.GtLength (by simp) (by simp)]
  rw [LengthMul.eq.Length.of.GtLength_0 (by simp)]
  rw [LengthCast.eq.Length.of.Eq (by simp)]
  rw [LengthRepeat.eq.Length.of.GtVal_0 (by simp)]
  rw [LengthCast.eq.Length.of.Eq (by rw [InsertIdxAppend.eq.Append_InsertIdx]; grind)]
  simp [LengthUnsqueeze.eq.Length.of.Gt_0]

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α (bz ++ [m, k]))
  (Y : NDArray α (bz ++ [k, n])) :
-- imply
  (X.bmm Y).length = X.length := by
-- proof
  cases bz <;> rfl


-- created on 2026-07-04
-- updated on 2026-12-13
