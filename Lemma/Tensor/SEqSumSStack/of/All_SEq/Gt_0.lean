import Lemma.Tensor.SEqSumSStack.of.All_SEq.Eq
open Tensor


@[path]
private lemma main
  [AddMonoid α]
  {X : Fin m → Tensor α s}
  {Y : Fin m → Tensor α s'}
-- given
  (h_m : m > 0)
  (h : ∀ i : Fin m, X[i] ≃ Y[i]) :
-- imply
  ∑ i < m, X[i] ≃ ∑ i < m, Y[i] := by
-- proof
  apply SEqSumSStack.of.All_SEq.Eq (h ⟨0, h_m⟩).left h

@[path]
private lemma ndarray
  [AddMonoid α]
  {X : Fin m → NDArray α s}
  {Y : Fin m → NDArray α s'}
-- given
  (h_m : m > 0)
  (h : ∀ i : Fin m, X[i] ≃ Y[i]) :
-- imply
  ([i : m] X[i]).sum 0 ≃ ([i : m] Y[i]).sum 0 := by
-- proof
  apply SEqSumSStack.of.All_SEq.Eq.ndarray (h ⟨0, h_m⟩).left h


-- created on 2026-07-22
-- updated on 2026-12-26
