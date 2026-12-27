import Lemma.Tensor.Sum.eq.Sum_Select
open Tensor


@[path]
private lemma main
  [AddCommMonoid α]
  {X : Tensor α s}
  {Y : Tensor α s'}
  {i : Fin s.length}
-- given
  (h_s : s = s')
  (h : ∀ k : Fin s[i], X.select i k ≃ Y.select ⟨i, by simp [← h_s]⟩ ⟨k, by simp [← h_s]⟩) :
-- imply
  X.sum i ≃ Y.sum i := by
-- proof
  rw [Sum.eq.Sum_Select]
  rw [Sum.eq.Sum_Select.of.GtLength]
  apply SEqSumS.of.All_SEq.Eq.Eq _ _ h
  repeat aesop

@[path]
private lemma ndarray
  [AddCommMonoid α]
  {X : NDArray α s}
  {Y : NDArray α s'}
  {i : Fin s.length}
-- given
  (h_s : s = s')
  (h : ∀ k : Fin s[i], X.select i k ≃ Y.select ⟨i, by simp [← h_s]⟩ ⟨k, by simp [← h_s]⟩) :
-- imply
  X.sum i ≃ Y.sum i := by
-- proof
  subst h_s
  rw [Sum.eq.Sum_Select.ndarray, Sum.eq.Sum_Select.ndarray]
  apply SEqSumS.of.All_SEq.Eq.Eq.ndarray
    (X := fun k : Fin s[i] => X.select i k)
    (Y := fun k : Fin s[i] => Y.select i k)
    (h_s := rfl) (h_n := rfl)
  intro k
  exact h k


-- created on 2025-11-06
-- updated on 2026-12-26
