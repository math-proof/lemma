module
public import Theorem.Bool.Atlas.v1.BooleanFunctions.code.NoiseSensitivity
public import Theorem.Bool.Atlas.v1.BooleanFunctions.code.InfluenceFourier
open Finset BigOperators BooleanFourier


/--
[one_sub_pow_le_mul_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Theorem45.lean)
-/
@[path]
private lemma one_sub_pow_le_mul_card_aux
  {t : ℝ}
  {k : ℕ}
-- given
  (ht₀ : t ≥ 0)
  (ht₁ : t ≤ 1) :
-- imply
  1 - (1 - t) ^ k ≤ t * k := by
-- proof
  induction k with
  | zero => simp
  | succ k ih =>
    have h1t : 0 ≤ 1 - t := by linarith [ht₁]
    have h1t' : 1 - t ≤ 1 := by linarith [ht₀]
    calc
      _ = 1 - (1 - t) ^ k * (1 - t) := by ring_nf
      _ = 1 - (1 - t) ^ k + (1 - t) ^ k * t := by ring
      _ ≤ t * k + (1 - t) ^ k * t := by linarith
      _ ≤ t * k + 1 * t := by
        have : (1 - t) ^ k ≤ 1 := pow_le_one₀ h1t h1t'
        nlinarith
      _ = t * (k + 1) := by ring
      _ = t * ↑(k + 1) := by push_cast; ring

/--
[noiseSensitivity_le_delta_mul_totalInfluenceReal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Theorem45.lean)
-/
@[path]
private lemma noiseSensitivity_le_delta_mul_totalInfluenceReal_aux
  {n : ℕ}
  {δ : ℝ}
  {f : (Fin n → Bool) → ℝ}
-- given
  (hδ₀ : δ ≥ 0)
  (hδ₁ : δ ≤ 1 / 2) :
-- imply
  (1 / 2 * ∑ S : Finset (Fin n), (1 - (1 - 2 * δ) ^ S.card) * fourierCoeff f S ^ 2) ≤ δ * totalInfluenceReal f := by
-- proof
  rw [totalInfluenceReal_eq_sum_card_fourierCoeff_sq]
  have h2δ_bound : 2 * δ ≤ 1 := by linarith [hδ₁]
  have h2δ_nonneg : 0 ≤ 2 * δ := by linarith [hδ₀]
  have h : ∀ S : Finset (Fin n),
    1 / 2 * ((1 - (1 - 2 * δ) ^ S.card) * fourierCoeff f S ^ 2) ≤
    δ * ((S.card : ℝ) * fourierCoeff f S ^ 2) := by
    intro S
    have hfc_sq : 0 ≤ fourierCoeff f S ^ 2 := sq_nonneg _
    have hbern : 1 - (1 - 2 * δ) ^ S.card ≤ 2 * δ * S.card :=
      one_sub_pow_le_mul_card_aux (t := 2 * δ) (k := S.card) h2δ_nonneg h2δ_bound
    calc
      _ ≤ 1 / 2 * (2 * δ * ↑S.card * fourierCoeff f S ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        exact mul_le_mul_of_nonneg_right hbern hfc_sq
      _ = δ * (↑S.card * fourierCoeff f S ^ 2) := by ring
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun S _ => h S)

/--
[noiseSensitivity_le_delta_mul_totalInfluence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/Theorem45.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {δ : ℝ}
  {f : (Fin n → Bool) → Bool}
-- given
  (hδ₀ : δ ≥ 0)
  (hδ₁ : δ ≤ 1 / 2) :
-- imply
  noiseSensitivity δ f ≤ δ * totalInfluenceReal (fun x => boolToReal (f x)) := by
-- proof
  rw [noiseSensitivity_eq_fourier_sum]
  exact noiseSensitivity_le_delta_mul_totalInfluenceReal_aux hδ₀ hδ₁


-- created on 2026-10-23
-- updated on 2026-12-06
