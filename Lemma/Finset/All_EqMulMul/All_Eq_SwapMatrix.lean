import Def.LinearAlgebra.Matrix.Permutation
import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow


@[path]
private lemma main
  {n : ℕ}
  {w : Fin n → Fin n → ℂ ^ [n, n]}
  {i t : Fin n}
-- given
  (h : ∀ i j, w i j = swapMatrix i j) :
-- imply
  ∀ j ∈ Finset.univ \ {i, t}, w t i * w t j * w t i = w i j := by
-- proof
  have mul : ∀ (i j : Fin n) (M : ℂ ^ [n, n]), swapMatrix i j * M = Matrix.of fun a b => M (Equiv.swap i j a) b := by
    intro i j M
    ext a b
    rw [Matrix.mul_apply]
    simp only [swapMatrix, Matrix.of_apply, KroneckerDelta]
    have hterm : ∀ k : Fin n,
        (↑(decide (Equiv.swap i j a = k)).toNat * M k b : ℂ) =
          if Equiv.swap i j a = k then M k b else 0 := by
      intro k
      by_cases hk : Equiv.swap i j a = k <;> simp [hk]
    simp only [hterm]
    rw [Finset.sum_eq_single (Equiv.swap i j a)]
    · simp
    ·
      intro k _ hk
      simp [Ne.symm hk]
    ·
      intro hx
      exact absurd (Finset.mem_univ _) hx
  intro j hj
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hj
  obtain ⟨hji, hjt⟩ := hj
  rw [h t i, h t j, h i j, Matrix.mul_assoc, mul, mul]
  have key : ∀ a, Equiv.swap t j (Equiv.swap t i a) = Equiv.swap t i (Equiv.swap i j a) := by
    intro a
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  ext a b
  simp only [Matrix.of_apply, swapMatrix, key, Equiv.swap_apply_self]


-- created on 2026-09-27
