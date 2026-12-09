import Lemma.Vector.Le0Mul.of.Ge_0.Ge_0
import Instance.Data.Tensor.Tensor
open Vector


@[path]
private lemma main
  [MulZeroClass α] [Preorder α] [PosMulMono α]
  {A B : Tensor α s}
-- given
  (h₀ : A ≥ 0)
  (h₁ : B ≥ 0) :
-- imply
  A * B ≥ 0 :=
-- proof
  Le0Mul.of.Ge_0.Ge_0 h₀ h₁

@[path]
private lemma ndarray
  [MulZeroClass α] [Preorder α] [PosMulMono α]
  {A B : NDArray α s}
-- given
  (h₀ : A ≥ 0)
  (h₁ : B ≥ 0) :
-- imply
  A * B ≥ 0 := by
-- proof
  intro i
  exact mul_nonneg (h₀ i) (h₁ i)


-- created on 2026-07-27
-- updated on 2026-12-09
