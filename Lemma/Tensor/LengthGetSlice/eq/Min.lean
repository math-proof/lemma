import Instance.Data.Tensor.Tensor
import Lemma.List.LengthSlice.eq.Min
open Tensor List


@[path]
private lemma main
-- given
  (X : Tensor α (s₀ :: s))
  (n : ℕ) :
-- imply
  X[:n].length = n ⊓ s₀ := by
-- proof
  unfold Tensor.getSlice
  repeat rw [Length.eq.Get_0.of.GtLength_0 (by simp)]
  simp
  apply LengthSlice.eq.Min

@[path]
private lemma ndarray
-- given
  (X : NDArray α (s₀ :: s))
  (n : ℕ) :
-- imply
  X[:n].length = n ⊓ s₀ :=
-- proof
  LengthSlice.eq.Min n s₀


-- created on 2025-08-04
-- updated on 2026-12-10
