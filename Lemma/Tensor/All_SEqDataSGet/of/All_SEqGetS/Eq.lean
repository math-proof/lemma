import Instance.Data.Tensor.Tensor
import Lemma.Tensor.SEqDataS.of.SEq
open Tensor


@[path]
private lemma main
  {a : Tensor α (n :: s₀)}
  {b : Tensor α (m :: s₁)}
-- given
  (h₀ : n = m)
  (h : ∀ i : Fin n, a[i] ≃ b[(⟨i, by simp [← h₀]⟩ : Fin m)]) :
-- imply
  ∀ i : Fin n, a[i].data ≃ b[(⟨i, by simp [← h₀]⟩ : Fin m)].data := by
-- proof
  intro i
  apply SEqDataS.of.SEq
  apply h i

@[path]
private lemma ndarray
  {a : NDArray α (n :: s₀)}
  {b : NDArray α (m :: s₁)}
-- given
  (h₀ : n = m)
  (h : ∀ i : Fin n, a[i] ＝ b[(⟨i, by simp [← h₀]⟩ : Fin m)]) :
-- imply
  ∀ i : Fin n, Function.SEq a[i].data b[(⟨i, by simp [← h₀]⟩ : Fin m)].data := by
-- proof
  intro i
  apply Tensor.SEqDataS.of.SEq.ndarray
  apply h i


-- created on 2025-05-29
-- updated on 2026-12-12
