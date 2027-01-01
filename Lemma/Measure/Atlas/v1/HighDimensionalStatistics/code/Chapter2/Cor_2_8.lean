import Mathlib
import Syntax.Term.Pow_Prod
import Initialize.Tactic.Attr.Basic
import Lemma.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter2.Thm_2_6
open Matrix Finset BigOperators MeasureTheory Real Measure
open scoped Matrix


/--
[cor_2_8_mse_prob](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter2/Cor_2_8.lean)
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  [NeZero (n : ℕ)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ}
  {X : ℝ ^ (n × d)}
  {θ_star : Fin d → ℝ}
  {ε : Ω → Fin n → ℝ}
  {θ_hat : Ω → Fin d → ℝ}
  {σ δ : ℝ}
-- given
  (h_k : k ≥ 1)
  (h_kd : 2 * k ≤ d)
  (h_σ : σ > 0)
  (h_δ_pos : δ > 0)
  (h_δ_le : δ ≤ 1)
  (h_hat_sparse : ∀ ω, (univ.filter (fun j => θ_hat ω j ≠ 0)).card ≤ k)
  (h_star_sparse : (univ.filter (fun j => θ_star j ≠ 0)).card ≤ k)
  (h_LS : ∀ ω, ∀ θ : Fin d → ℝ, (univ.filter (fun j => θ j ≠ 0)).card ≤ k →
    (X *ᵥ θ_star + ε ω - X *ᵥ θ_hat ω) ⬝ᵥ (X *ᵥ θ_star + ε ω - X *ᵥ θ_hat ω) ≤
    (X *ᵥ θ_star + ε ω - X *ᵥ θ) ⬝ᵥ (X *ᵥ θ_star + ε ω - X *ᵥ θ))
  (h_subG : ∀ v : Fin n → ℝ, 1 ≥ v ⬝ᵥ v → ∀ s : ℝ,
    Integrable (fun ω => Real.exp (s * ε ω ⬝ᵥ v)) μ ∧
    ∫ ω, Real.exp (s * ε ω ⬝ᵥ v) ∂μ ≤ Real.exp (s ^ 2 * σ ^ 2 / 2)) :
-- imply
  μ {ω | 1 / (n : ℝ) * (X *ᵥ (θ_hat ω - θ_star)) ⬝ᵥ (X *ᵥ (θ_hat ω - θ_star)) ≤
    32 * σ ^ 2 / ↑n * (2 * ↑k * Real.log (Real.exp 1 * ↑d / (2 * ↑k)) + 2 * ↑k * Real.log 6 + Real.log (1 / δ))} ≥
    ENNReal.ofReal (1 - δ) :=
-- proof
  thm_2_6_sparse_ls_high_prob (X := X) (θstar := θ_star) (ε := ε) (θhat := θ_hat)
    (k := k) (σ := σ) (δ := δ) (Nat.pos_of_ne_zero (NeZero.ne n)) h_k h_kd h_σ h_δ_pos h_δ_le
    h_hat_sparse h_star_sparse h_LS h_subG


-- created on 2026-10-23
-- updated on 2027-01-01
-- Accepted style lint (path-preserving): fin-getelem-app is a false positive
-- (the index `j` in `univ.filter (fun j => θ_star j ≠ 0)` has no known type yet,
-- so `θ_star[j]` cannot infer `j : Fin d`);
-- prefer-unicode-pow left as `^ 2` because the `²` postfix is not in scope here.
