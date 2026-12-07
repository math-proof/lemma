import Instance.Algebra.Polynomial.Polyroots
import Lemma.Complex.ArgPow_Inv.eq.DivArg
import Lemma.Complex.Eq_Mul_Pow_SubCeilS.of.Pow_3
open Complex


@[path]
private lemma main
  {p : ℂ}
-- given
  (h : p.arg ∈ Set.Ioc (-π) (-π / 3)) :
-- imply
  ∛(p ^ (3 : ℕ)) = p * (I * (2 * π / 3)).exp := by
-- proof
  have hcube : (∛(p ^ (3 : ℕ))) ^ (3 : ℕ) = p ^ (3 : ℕ) := by
    simpa only [Root.cubic, Nat.cast_ofNat] using cpow_ofNat_inv_pow (p ^ (3 : ℕ)) 3
  have harg : 3 * (∛(p ^ (3 : ℕ))).arg = (p ^ (3 : ℕ)).arg := by
    simp only [Root.cubic]
    rw [show (3 : ℂ)⁻¹ = ((3 : ℕ) : ℂ)⁻¹ by norm_num, ArgPow_Inv.eq.DivArg]
    push_cast
    ring
  have hπ : 0 < 2 * π := by positivity
  have hroot : ⌈3 * (∛(p ^ (3 : ℕ))).arg / (2 * π) - 1 / 2⌉ = (0 : ℤ) := by
    rw [harg, Int.ceil_eq_iff]
    constructor <;> norm_num
    ·
      have hlo := (lt_div_iff₀ hπ).2 (show (-1 / 2 : ℝ) * (2 * π) < (p ^ (3 : ℕ)).arg by
        linarith only [neg_pi_lt_arg (p ^ (3 : ℕ))])
      linarith
    ·
      have hhi := (div_le_iff₀ hπ).2 (show (p ^ (3 : ℕ)).arg ≤ (1 / 2 : ℝ) * (2 * π) by
        linarith only [arg_le_pi (p ^ (3 : ℕ))])
      linarith
  have hp : ⌈3 * p.arg / (2 * π) - 1 / 2⌉ = (-1 : ℤ) := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
    ·
      have hlo := (lt_div_iff₀ hπ).2 (show (-3 / 2 : ℝ) * (2 * π) < 3 * p.arg by
        linarith only [h.1])
      linarith
    ·
      have hhi := (div_le_iff₀ hπ).2 (show 3 * p.arg ≤ (-1 / 2 : ℝ) * (2 * π) by
        linarith only [h.2])
      linarith
  have heq := Eq_Mul_Pow_SubCeilS.of.Pow_3 hcube
  dsimp only at heq
  rw [hroot, hp] at heq
  simpa using heq


-- created on 2021-03-08
-- updated on 2026-12-07
