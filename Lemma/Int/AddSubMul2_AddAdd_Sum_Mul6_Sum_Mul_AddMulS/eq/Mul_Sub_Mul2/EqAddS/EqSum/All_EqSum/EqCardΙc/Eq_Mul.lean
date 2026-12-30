import Initialize.Tactic.Attr.Basic
open scoped BigOperators


/--
[AlgebraicCurve_CellDissection_euler_count_grid](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicCurve_CellDissection_euler_count_grid.lean)
-/
@[path]
private lemma main
  [Fintype ιc] [Fintype ιp]
  {h₀ : ιc → Type*} [∀ b, Fintype (h₀ b)]
  {n J K h₁ h₂ : ℕ} {g : ℤ}
  {h₃ : ∀ b, h₀ b → ℕ}
  {h₄ : ιp → ℕ}
-- given
  (h₅ : h₁ + h₂ = J * K)
  (h₆ : Fintype.card ιc = h₂)
  (h₇ : ∀ b, ∑ w, h₃ b w = n)
  (h₈ : ∑ q, h₄ q = n)
  (h₉ : (∑ b, ∑ w, ((h₃ b w : ℤ) - 1)) + ∑ q, ((h₄ q : ℤ) - 1) = 2 * g - 2 + 2 * (n : ℤ)) :
-- imply
  2 * ((n : ℤ) * ((J + 1) * (K + 1) + J * K + K)) -
      ((6 * n * h₁ : ℤ) + (∑ b, ∑ w, (6 * h₃ b w : ℤ)) + ∑ q, ((h₄ q : ℤ) * (2 * J + 4 * K))) +
      2 * ((n * h₁ : ℤ) + (∑ b, (Fintype.card (h₀ b) : ℤ)) + Fintype.card ιp) =
    2 * (2 - 2 * g) := by
-- proof
  have hcap' : ∀ b : ιc, (∑ w, ((h₃ b w : ℤ) - 1)) = (n : ℤ) - Fintype.card (h₀ b) := by
    intro b
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h₇ b]
    simp
  have hinf' : (∑ q, ((h₄ q : ℤ) - 1)) = (n : ℤ) - Fintype.card ιp := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h₈]
    simp
  have hS : (∑ b, ∑ w, ((h₃ b w : ℤ) - 1)) = (h₂ : ℤ) * n - ∑ b, (Fintype.card (h₀ b) : ℤ) := by
    simp only [hcap']
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, h₆]
    simp
  have h6 : (∑ b, ∑ w, (6 * h₃ b w : ℤ)) = 6 * (n : ℤ) * h₂ := by
    have h6n : (∑ b, ∑ w, 6 * h₃ b w) = 6 * n * h₂ := by
      simp only [← Finset.mul_sum, h₇, Finset.sum_const, Finset.card_univ, h₆, smul_eq_mul]
      ring
    exact_mod_cast h6n
  have hp : (∑ q, ((h₄ q : ℤ) * (2 * J + 4 * K))) = (n : ℤ) * (2 * J + 4 * K) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, h₈]
  have hJK' : (h₁ : ℤ) + h₂ = J * K := by
    exact_mod_cast h₅
  linear_combination -4 * (n : ℤ) * hJK' - 2 * h₉ - h6 - hp + 2 * hS + 2 * hinf'


-- created on 2026-10-13
-- updated on 2026-12-30
