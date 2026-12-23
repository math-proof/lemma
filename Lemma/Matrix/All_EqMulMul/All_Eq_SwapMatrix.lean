import Def.LinearAlgebra.Matrix.Permutation
import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow


@[path]
private lemma main
  {n : ℕ}
  {w : Fin (n + 1) → Fin (n + 1) → ℂ ^ [(n + 1), (n + 1)]}
  {i : Fin (n + 1)}
-- given
  (h : ∀ i j, w i j = swapMatrix i j) :
-- imply
  ∀ j ∈ Finset.univ \ {0, i}, w 0 i * w 0 j * w 0 i = w i j := by
-- proof
  have mul : ∀ (i j : Fin (n + 1)) (M : ℂ ^ [(n + 1), (n + 1)]), swapMatrix i j * M = Matrix.of fun a b => M (Equiv.swap i j a) b := by
    intro i j M
    ext a b
    rw [Matrix.mul_apply]
    simp only [swapMatrix, Matrix.of_apply, KroneckerDelta]
    have hterm : ∀ k : Fin (n + 1),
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
  obtain ⟨hjt, hji⟩ := hj
  rw [h 0 i, h 0 j, h i j, Matrix.mul_assoc, mul, mul]
  have key : ∀ a, Equiv.swap 0 j (Equiv.swap 0 i a) = Equiv.swap 0 i (Equiv.swap i j a) := by
    intro a
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  ext a b
  simp only [Matrix.of_apply, swapMatrix, key, Equiv.swap_apply_self]

@[path]
private lemma swap_conj
  {n : ℕ}
  {w : Fin (n + 1) → Fin (n + 1) → ℂ ^ [(n + 1), (n + 1)]}
-- given
  (h₀ : ∀ i j, w i j = swapMatrix i j)
  (t i : Fin (n + 1)) :
-- imply
  ∀ j ∈ Finset.univ \ {i, t}, w t i * w t j * w t i = w i j := by
-- proof
  have mul : ∀ (p q : Fin (n + 1)) (M : ℂ ^ [(n + 1), (n + 1)]),
      swapMatrix p q * M = Matrix.of fun a b => M (Equiv.swap p q a) b := by
    intro p q M
    ext a b
    rw [Matrix.mul_apply]
    simp only [swapMatrix, Matrix.of_apply, KroneckerDelta]
    have hterm : ∀ k : Fin (n + 1),
        (↑(decide (Equiv.swap p q a = k)).toNat * M k b : ℂ) =
          if Equiv.swap p q a = k then M k b else 0 := by
      intro k
      by_cases hk : Equiv.swap p q a = k <;> simp [hk]
    simp only [hterm]
    rw [Finset.sum_eq_single (Equiv.swap p q a)]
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
  rw [h₀ t i, h₀ t j, h₀ i j, Matrix.mul_assoc, mul, mul]
  have key : ∀ a, Equiv.swap t j (Equiv.swap t i a) = Equiv.swap t i (Equiv.swap i j a) := by
    intro a
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  ext a b
  simp only [Matrix.of_apply, swapMatrix, key, Equiv.swap_apply_self]


-- created on 2020-08-23
-- updated on 2026-12-23
