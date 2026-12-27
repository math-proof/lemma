import Lemma.Tensor.SEqSumSStack.of.All_SEq.Eq.Gt_0
open Tensor


@[path]
private lemma main
  [AddMonoid α]
  {X : Fin m → Tensor α s}
  {Y : Fin n → Tensor α s'}
-- given
  (h_s : s = s')
  (h_n : m = n)
  (h : ∀ i : Fin m, X i ≃ Y ⟨i, by grind⟩) :
-- imply
  ∑ i < m, X i ≃ ∑ i < n, Y i := by
-- proof
  if h_m : m = 0 then
    subst h_m h_n
    aesop
  else
    apply SEqSumSStack.of.All_SEq.Eq.Gt_0 _ h_n h
    omega

@[path]
private lemma ndarray
  [AddMonoid α]
  {X : Fin m → NDArray α s}
  {Y : Fin n → NDArray α s'}
-- given
  (h_s : s = s')
  (h_n : m = n)
  (h : ∀ i : Fin m, X[i] ≃ Y ⟨i, by grind⟩) :
-- imply
  ([i : m] X[i]).sum 0 ≃ ([i : n] Y[i]).sum 0 := by
-- proof
  subst h_s
  if h_m : m = 0 then
    subst h_m h_n
    aesop
  else
    apply SEqSumSStack.of.All_SEq.Eq.Gt_0.ndarray _ h_n h
    omega


-- created on 2026-07-23
-- updated on 2026-12-26
