module

public import Mathlib
public import Lemma.Real.Atlas.v1.DifferentialAnalysis.code.SchwartzCutoffConvergence

open Filter Topology Metric
open scoped NNReal

public noncomputable section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [HasContDiffBump E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iterated Fréchet derivatives of the bumps `bumpSeq m` are uniformly bounded
in both `m` and the order `N ≤ n` by a constant `C`. -/
theorem SchwartzMap.bumpSeq_iteratedFDeriv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E]
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (N : ℕ), N ≤ n → ∀ (x : E),
      ‖iteratedFDeriv ℝ N (fun y => (SchwartzMap.bumpSeq (E := E) m y : ℝ)) x‖ ≤ C := by
  sorry

/-- The Schwartz seminorm of `χ_m f` is bounded uniformly in `m` by a constant
depending only on seminorms of `f`, via the Leibniz rule and the previous bump bound. -/
theorem SchwartzMap.seminorm_bumpCutoffMul_le_of_seminorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (f : SchwartzMap E F) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (SchwartzMap.seminorm 𝕜 k j) (SchwartzMap.bumpCutoffMul m f) ≤ C := by
  obtain ⟨B, hB, hBd⟩ := SchwartzMap.bumpSeq_iteratedFDeriv_le (E := E) j
  refine ⟨∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * B * (SchwartzMap.seminorm 𝕜 k (j - i)) f, ?_, fun m => ?_⟩
  · apply Finset.sum_nonneg; intro i _; positivity
  · apply SchwartzMap.seminorm_le_bound 𝕜 k j _ (by
      apply Finset.sum_nonneg; intro i _; positivity)
    intro x
    have hfun_eq : ⇑(SchwartzMap.bumpCutoffMul m f) =
        fun y => (SchwartzMap.bumpSeq (E := E) m y) • f y := by
      ext y; exact SchwartzMap.bumpCutoffMul_apply
    rw [hfun_eq]
    have hleib := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (@ContinuousLinearMap.lsmul ℝ F _ _ _ ℝ _ _ _ _ _)
      ((SchwartzMap.bumpSeq m).contDiff) (f.smooth') x (n := j) (by exact_mod_cast le_top)
      ContinuousLinearMap.opNorm_lsmul_le
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (fun y => (SchwartzMap.bumpSeq (E := E) m y : ℝ) • f y) x‖
        ≤ ‖x‖ ^ k * (∑ i ∈ Finset.range (j + 1), ↑(j.choose i) *
            ‖iteratedFDeriv ℝ i (fun y => (SchwartzMap.bumpSeq (E := E) m y : ℝ)) x‖ *
            ‖iteratedFDeriv ℝ (j - i) (⇑f) x‖) := by
          gcongr
          exact hleib
      _ = ∑ i ∈ Finset.range (j + 1), ↑(j.choose i) *
            ‖iteratedFDeriv ℝ i (fun y => (SchwartzMap.bumpSeq (E := E) m y : ℝ)) x‖ *
            (‖x‖ ^ k * ‖iteratedFDeriv ℝ (j - i) (⇑f) x‖) := by
          rw [Finset.mul_sum]; congr 1; ext i; ring
      _ ≤ ∑ i ∈ Finset.range (j + 1), ↑(j.choose i) * B *
            (SchwartzMap.seminorm 𝕜 k (j - i)) f := by
          apply Finset.sum_le_sum; intro i hi
          gcongr
          · exact hBd m i (Finset.mem_range_succ_iff.mp hi) x
          · exact SchwartzMap.le_seminorm 𝕜 k (j - i) f x


/-- Quantitative cutoff convergence: there exists a constant `C` such that
`‖f - χ_m f‖_{k,j} ≤ C / (m + 1)` for all `m`, expressing the geometric rate at
which `χ_m f → f` in the Schwartz topology. -/
theorem SchwartzMap.bumpCutoffMul_seminorm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F]
    (f : SchwartzMap E F) (k j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      (SchwartzMap.seminorm 𝕜 k j) (f - SchwartzMap.bumpCutoffMul m f) ≤ C / (↑m + 1) := by

  obtain ⟨B, hB, hBm⟩ := SchwartzMap.seminorm_bumpCutoffMul_le_of_seminorm 𝕜 f (k + 1) j

  refine ⟨(SchwartzMap.seminorm 𝕜 (k + 1) j) f + B, by positivity, fun m => ?_⟩

  have hstep : (SchwartzMap.seminorm 𝕜 k j) (f - SchwartzMap.bumpCutoffMul m f) ≤
      (SchwartzMap.seminorm 𝕜 (k + 1) j) (f - SchwartzMap.bumpCutoffMul m f) /
        ((↑m : ℝ) + 1) := by
    apply SchwartzMap.seminorm_le_div_of_vanish
    · positivity
    intro x hx
    exact SchwartzMap.iteratedFDeriv_sub_bumpCutoffMul_eq_zero hx

  have htri : (SchwartzMap.seminorm 𝕜 (k + 1) j) (f - SchwartzMap.bumpCutoffMul m f) ≤
      (SchwartzMap.seminorm 𝕜 (k + 1) j) f + B := by
    calc (SchwartzMap.seminorm 𝕜 (k + 1) j) (f - SchwartzMap.bumpCutoffMul m f)
        ≤ (SchwartzMap.seminorm 𝕜 (k + 1) j) f +
          (SchwartzMap.seminorm 𝕜 (k + 1) j) (SchwartzMap.bumpCutoffMul m f) :=
          map_sub_le_add _ _ _
      _ ≤ (SchwartzMap.seminorm 𝕜 (k + 1) j) f + B := by gcongr; exact hBm m

  calc (SchwartzMap.seminorm 𝕜 k j) (f - SchwartzMap.bumpCutoffMul m f)
      ≤ (SchwartzMap.seminorm 𝕜 (k + 1) j) (f - SchwartzMap.bumpCutoffMul m f) /
          ((↑m : ℝ) + 1) := hstep
    _ ≤ ((SchwartzMap.seminorm 𝕜 (k + 1) j) f + B) / ((↑m : ℝ) + 1) := by
        exact div_le_div_of_nonneg_right htri (by positivity)

namespace SchwartzMap

/-- Cutoff convergence (Melrose Lemma 8.8): every Schwartz seminorm of `f - χ_m f`
tends to `0` as `m → ∞`, hence `χ_m f → f` in the Schwartz topology. -/
theorem seminorm_cutoff_sub_tendsto (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F]
    (f : SchwartzMap E F) (k j : ℕ) :
    Tendsto (fun m => (SchwartzMap.seminorm 𝕜 k j) (f - bumpCutoffMul m f)) atTop (nhds 0) := by
  obtain ⟨C, hC, hCm⟩ := bumpCutoffMul_seminorm_le 𝕜 f k j
  apply squeeze_zero (fun m => apply_nonneg _ _) hCm
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((↑n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => C * ((1 : ℝ) / ((↑n : ℝ) + 1))) atTop (nhds 0) := by
    convert h1.const_mul C using 1
    ext; ring
  exact h2.congr (fun n => by ring)

end SchwartzMap
