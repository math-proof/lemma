import Lemma.List.Swap.eq.Permute__Neg1.of.GtLength
import Lemma.Tensor.SumPermute.as.PermuteSum.of.Ge
import Lemma.Tensor.T.as.Permute__Neg1.of.GtLength_0
open Bool List Tensor


@[path]
private lemma main
  [AddCommMonoid α]
  -- [Add α] [Zero α]
-- given
  (X : Tensor α [m, n]) :
-- imply
  X.sum 1 = Xᵀ.sum 0 := by
-- proof
  rw [Tensor.T.eq.Cast_Permute__Neg1.of.GtLength_0 (by simp)]
  rw [SumCast.eq.Cast_Sum.of.Eq (by erw [Permute__Neg1.eq.Swap.of.GtLength (by simp)]; simp)]
  apply Eq_Cast.of.SEq
  simp
  symm
  apply SumPermute.as.PermuteSum.of.Ge (by simp)

@[path]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (X : NDArray α [m, n]) :
-- imply
  X.sum 1 = X.T.sum 0 := by
-- proof
  rw [T.eq.Cast_Permute__Neg1.of.GtLength_0.ndarray (by simp)]
  rw [SumCast.eq.Cast_Sum.of.Eq.ndarray (by erw [Permute__Neg1.eq.Swap.of.GtLength (by simp)]; simp)]
  apply Eq_Cast.of.SEq
  simp
  symm
  apply SumPermute.as.PermuteSum.of.Ge.ndarray (by simp)


-- created on 2026-07-22
-- updated on 2026-12-29
