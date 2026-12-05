module
public import Theorem.Bool.Atlas.v1.BooleanFunctions.code.NoiseStability
public import Theorem.Bool.Atlas.v1.BooleanFunctions.code.NoiseStabilityBounds
open Finset BigOperators BooleanFourier


/--
[noiseStability_mono](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/NoiseStabilityMono.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {ρ σ : ℝ}
  {f : (Fin n → Bool) → ℝ}
-- given
  (hρ₀ : ρ ≥ 0)
  (hρσ : ρ ≤ σ) :
-- imply
  noiseStability ρ f ≤ noiseStability σ f := by
-- proof
  rw [noiseStability_eq_sum, noiseStability_eq_sum]
  apply Finset.sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_right
  · exact pow_le_pow_left₀ hρ₀ hρσ S.card
  · exact sq_nonneg _

/--
[noiseStability_at_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/NoiseStabilityMono.lean)
-/
@[path]
private lemma at_zero_aux
  {n : ℕ}
  {f : (Fin n → Bool) → ℝ} :
-- imply
  noiseStability 0 f = fourierCoeff f ∅ ^ 2 :=
-- proof
  noiseStability_zero

/--
[noiseStability_at_one_of_boolean](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/NoiseStabilityMono.lean)
-/
@[path]
private lemma at_one_of_boolean_aux
  {n : ℕ}
  {f : (Fin n → Bool) → Bool} :
-- imply
  noiseStability 1 (fun x => boolToReal (f x)) = 1 := by
-- proof
  rwa [noiseStability_one, parseval_signed]

/--
[noiseStability_bounds_of_boolean](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/NoiseStabilityMono.lean)
-/
@[path]
private lemma bounds_of_boolean_aux
  {n : ℕ}
  {ρ : ℝ}
  {f : (Fin n → Bool) → Bool}
-- given
  (hρ₀ : ρ ≥ 0)
  (hρ₁ : ρ ≤ 1) :
-- imply
  fourierCoeff (fun x => boolToReal (f x)) ∅ ^ 2 ≤ noiseStability ρ (fun x => boolToReal (f x)) ∧ noiseStability ρ (fun x => boolToReal (f x)) ≤ 1 :=
-- proof
  noiseStability_bounds_boolean hρ₀ hρ₁


-- created on 2026-10-23
-- updated on 2026-12-05
