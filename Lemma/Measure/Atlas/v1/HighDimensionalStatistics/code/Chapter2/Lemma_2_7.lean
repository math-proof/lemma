module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Real Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lemma_2_7_binom_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter2/Lemma_2_7.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
-- given
  (hk : 1 ≤ k)
  (_hkn : k ≤ n) :
-- imply
  (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
-- proof
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkf_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
  have hkk_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
    pow_div_factorial_le_exp (k : ℝ) (le_of_lt hk_pos) k
  have rhs_eq : (Real.exp 1 * ↑n / ↑k) ^ k = Real.exp ↑k * ((↑n) ^ k / (↑k) ^ k) := by
    rw [mul_div_assoc, mul_pow, exp_one_pow, div_pow]
  rw [rhs_eq]
  calc (n.choose k : ℝ)
    ≤ (n : ℝ) ^ k / (k ! : ℝ) := h1
    _ = ((n : ℝ) ^ k / (k : ℝ) ^ k) * ((k : ℝ) ^ k / (k ! : ℝ)) := by field_simp
    _ ≤ ((n : ℝ) ^ k / (k : ℝ) ^ k) * Real.exp (k : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Real.exp ↑k * ((↑n) ^ k / (↑k) ^ k) := by ring


/--
[lemma_2_7_binom_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter2/Lemma_2_7.lean)
-/
public abbrev lemma_2_7_binom_bound := @_root_.main

/--
[lemma_2_7](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter2/Lemma_2_7.lean)
-/
@[path]
private lemma lemma_2_7_path
  {n k : ℕ}
-- given
  (hk : 1 ≤ k)
  (hkn : k ≤ n) :
-- imply
  (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k :=
-- proof
  main hk hkn


-- created on 2026-10-23
-- updated on 2026-12-30