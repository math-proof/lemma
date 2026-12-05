module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.UncoveredBatch3
open Finset BigOperators BooleanFourier


public section

namespace BooleanFourier

/--
[monotone_fourierCoeff_singleton_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/UncoveredBatch3.lean)
-/
@[path]
theorem monotone_fourierCoeff_singleton_nonneg
  {n : ℕ}
  {f : (Fin n → Bool) → Bool}
  {i : Fin n}
-- given
  (hf : IsMonotone f) :
-- imply
  0 ≤ fourierCoeff (fun x => boolToReal (f x)) {i} := by
-- proof
  rw [Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.monotone_fourierCoeff_singleton_eq_influence hf]
  simp only [influence]
  positivity

end BooleanFourier

namespace BooleanFourier

/--
[spectral_sample_expected_cardinality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/UncoveredBatch3.lean)
-/
@[path]
theorem spectral_sample_expected_cardinality
  {n : ℕ}
  {f : (Fin n → Bool) → ℝ} :
-- imply
  ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff f S ^ 2 = ∑ i : Fin n, fourierInfluence f i := by
-- proof
  classical
  unfold fourierInfluence
  have key : ∀ S : Finset (Fin n),
    (S.card : ℝ) * fourierCoeff f S ^ 2 =
    ∑ i : Fin n, if i ∈ S then fourierCoeff f S ^ 2 else 0 := by
    intro S
    have h1 : (S.card : ℝ) = ∑ i : Fin n,
      if i ∈ S then (1 : ℝ) else 0 := by
      trans ((Finset.univ.filter (fun i : Fin n => i ∈ S)).card : ℝ)
      · congr 1
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      · rw [← Finset.sum_boole]
    rw [h1, Finset.sum_mul]
    congr 1
    ext i
    split_ifs <;> ring
  simp_rw [key]
  rw [Finset.sum_comm]

end BooleanFourier

/--
[BooleanFourier.noiseSensitivity_dictator](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/UncoveredBatch3.lean)
-/
@[path]
theorem BooleanFourier.noiseSensitivity_dictator
  {n : ℕ}
  {δ : ℝ}
-- given
  (hn : 0 < n) :
-- imply
  BooleanFourier.noiseSensitivity δ (fun x : Fin n → Bool => x ⟨0, hn⟩) = δ := by
-- proof
  unfold BooleanFourier.noiseSensitivity
  have hfun : (fun x : Fin n → Bool => BooleanFourier.boolToReal (x ⟨0, hn⟩)) =
    BooleanFourier.chi ({⟨0, hn⟩} : Finset (Fin n)) := by
    funext x
    exact (BooleanFourier.chi_singleton ⟨0, hn⟩ x).symm
  rw [hfun, BooleanFourier.noiseStability_chi_singleton]
  ring

/--
[BooleanFourier.noiseSensitivity_le_totalInfluence_mul_delta](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/UncoveredBatch3.lean)
-/
@[path]
theorem BooleanFourier.noiseSensitivity_le_totalInfluence_mul_delta
  {n : ℕ}
  {f : (Fin n → Bool) → Bool}
  {δ : ℝ}
-- given
  (_hδ0 : 0 ≤ δ)
  (hδ1 : δ ≤ 1 / 2) :
-- imply
  BooleanFourier.noiseSensitivity δ f ≤ δ * BooleanFourier.totalInfluence f := by
-- proof
  rw [BooleanFourier.noiseSensitivity_eq_fourier_sum]
  rw [totalInfluence_eq_weighted_fourier']
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  have hcoeff_sq : (0 : ℝ) ≤ BooleanFourier.fourierCoeff
    (fun x => BooleanFourier.boolToReal (f x)) S ^ 2 := sq_nonneg _
  suffices h : 1 / 2 * (1 - (1 - 2 * δ) ^ S.card) ≤ δ * ↑S.card by
    have h1 : 1 / 2 * ((1 - (1 - 2 * δ) ^ S.card) *
      BooleanFourier.fourierCoeff (fun x => BooleanFourier.boolToReal (f x)) S ^ 2) =
      (1 / 2 * (1 - (1 - 2 * δ) ^ S.card)) *
        BooleanFourier.fourierCoeff (fun x => BooleanFourier.boolToReal (f x)) S ^ 2 := by
      ring
    have h2 : δ * (↑S.card * BooleanFourier.fourierCoeff
      (fun x => BooleanFourier.boolToReal (f x)) S ^ 2) =
      (δ * ↑S.card) *
        BooleanFourier.fourierCoeff (fun x => BooleanFourier.boolToReal (f x)) S ^ 2 := by
      ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right h hcoeff_sq
  have hρ : 0 ≤ 1 - 2 * δ := by linarith
  suffices bernoulli : ∀ k : ℕ, 1 - ↑k * (2 * δ) ≤ (1 - 2 * δ) ^ k by
    have key : 1 - (1 - 2 * δ) ^ S.card ≤ ↑S.card * (2 * δ) := by linarith [bernoulli S.card]
    linarith
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have : (1 - 2 * δ) ^ (m + 1) ≥ 1 - (↑m + 1) * (2 * δ) := by
      calc (1 - 2 * δ) ^ (m + 1)
        = (1 - 2 * δ) ^ m * (1 - 2 * δ) := pow_succ _ _
        _ ≥ (1 - ↑m * (2 * δ)) * (1 - 2 * δ) := by
          apply mul_le_mul_of_nonneg_right ih hρ
        _ = 1 - (↑m + 1) * (2 * δ) + ↑m * (2 * δ) ^ 2 := by ring
        _ ≥ 1 - (↑m + 1) * (2 * δ) := by
          linarith [mul_nonneg (Nat.cast_nonneg' m) (sq_nonneg (2 * δ))]
    push_cast at this ⊢
    linarith


-- created on 2026-10-23
