import Lemma.Tensor.SEqSumSStack.of.All_SEq.Gt_0
open Tensor


@[path]
private lemma main
  [AddMonoid α]
  {X : Fin m → Tensor α s}
  {Y : Fin n → Tensor α s'}
-- given
  (h_m : m > 0)
  (h_n : m = n)
  (h : ∀ i : Fin m, X i ≃ Y ⟨i, by grind⟩) :
-- imply
  ∑ i < m, X i ≃ ∑ i < n, Y i := by
-- proof
  subst h_n
  simp at h
  apply SEqSumSStack.of.All_SEq.Gt_0 h_m h

@[path]
private lemma ndarray
  [AddMonoid α]
  {X : Fin m → NDArray α s}
  {Y : Fin n → NDArray α s'}
-- given
  (h_m : m > 0)
  (h_n : m = n)
  (h : ∀ i : Fin m, X[i] ≃ Y ⟨i, by grind⟩) :
-- imply
  ([i : m] X[i]).sum 0 ≃ ([i : n] Y[i]).sum 0 := by
-- proof
  subst h_n
  simp at h
  apply SEqSumSStack.of.All_SEq.Gt_0.ndarray h_m h


-- created on 2026-07-22
-- updated on 2026-12-26
