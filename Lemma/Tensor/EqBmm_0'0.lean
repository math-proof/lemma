import Lemma.Tensor.EqT0'0
import Lemma.Tensor.EqUnsqueeze0'0
import Lemma.Tensor.Repeat0.eq.Zero
import Instance.Data.Tensor.Tensor
import Lemma.Nat.EqMul_0'0
import Lemma.Tensor.EqSum0_0
import Lemma.List.EraseIdxAppend.eq.Append_EraseIdx.of.LeLength
open List Nat Tensor


@[path]
private lemma main
  [NonUnitalNonAssocSemiring α]
  {b_z : List ℕ} {m k n : ℕ}
-- given
  (X : Tensor α (b_z ++ [m, k])) :
-- imply
  X.bmm (0 : Tensor α (b_z ++ [k, n])) = 0 := by
-- proof
  simp only [Tensor.bmm, Tensor.EqT0'0]
  rw [EqCast_0'0.of.Eq (by simp [SwapAppend.eq.Append_Swap.of.LeLength.LeLength])]
  simp only [EqUnsqueeze0'0]
  rw [EqCast_0'0.of.Eq (by simp [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength])]
  simp only [Repeat0.eq.Zero]
  rw [EqCast_0'0.of.Eq (by simp)]
  simp only [Nat.EqMul_0'0, EqSum0_0]
  rw [EqCast_0'0.of.Eq (by simp [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength])]

@[path]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
  {b_z : List ℕ} {m k n : ℕ}
-- given
  (X : NDArray α (b_z ++ [m, k])) :
-- imply
  X.bmm (0 : NDArray α (b_z ++ [k, n])) = 0 := by
-- proof
  simp only [NDArray.bmm, EqT0'0.ndarray]
  rw [EqCast_0'0.of.Eq.ndarray (by simp [SwapAppend.eq.Append_Swap.of.LeLength.LeLength])]
  simp only [EqUnsqueeze0'0.ndarray]
  rw [EqCast_0'0.of.Eq.ndarray (by simp [InsertIdxAppend.eq.Append_InsertIdx.of.LeLength])]
  simp only [Repeat0.eq.Zero.ndarray]
  rw [EqCast_0'0.of.Eq.ndarray (by simp)]
  have hmul : ∀ Y : NDArray α (b_z ++ [m, n, k]),
      Y * (0 : NDArray α (b_z ++ [m, n, k])) = 0 := by
    intro Y
    apply ndarray_data_injective
    funext i
    exact mul_zero (Y.data i)
  rw [hmul, EqSum0_0.ndarray]
  rw [EqCast_0'0.of.Eq.ndarray (by simp [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength])]


-- created on 2026-09-16
-- updated on 2026-12-21
