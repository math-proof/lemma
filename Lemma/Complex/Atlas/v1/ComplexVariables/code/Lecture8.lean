module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ComplexVariables.code.Lecture8
open Complex MeasureTheory intervalIntegral Set Function Real
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[complex_line_integral_substitution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture8.lean)
-/
@[path]
private lemma main
  {f : ℂ → ℂ}
  {φ : ℂ → ℂ}
  {γ : ℝ → ℂ}
  {a b : ℝ}
  {Ω : Set ℂ}
-- given
  (hΩ : IsOpen Ω)
  (hφ : DifferentiableOn ℂ φ Ω)
  (hγ_diff : ∀ t ∈ uIcc a b, DifferentiableAt ℝ γ t)
  (hγ_mem : ∀ t ∈ uIcc a b, γ t ∈ Ω) :
-- imply
  complexLineIntegral f (φ ∘ γ) a b = complexLineIntegral (fun z => f (φ z) * deriv φ z) γ a b := by
-- proof
  unfold complexLineIntegral
  simp only [Function.comp_def]
  apply integral_congr
  intro t ht
  dsimp only
  have hγt : DifferentiableAt ℝ γ t := hγ_diff t ht
  have hφγt : DifferentiableAt ℂ φ (γ t) :=
    hφ.differentiableAt (hΩ.mem_nhds (hγ_mem t ht))
  have hchain : deriv (fun t => φ (γ t)) t = deriv φ (γ t) * deriv γ t :=
    (hφγt.hasDerivAt.comp t hγt.hasDerivAt).deriv
  rw [hchain]
  ring


/--
[complex_line_integral_substitution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture8.lean)
-/
public abbrev complex_line_integral_substitution := @_root_.main

/--
[circleMap_zero_add_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture8.lean)
-/
@[path]
private lemma circleMap_zero_add_pi_path
  {R θ : ℝ} :
-- imply
  circleMap 0 R (θ + π) = -circleMap 0 R θ := by
-- proof
  simp only [circleMap_zero, ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring


/--
[circleMap_zero_add_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture8.lean)
-/
public abbrev circleMap_zero_add_pi := @_root_.circleMap_zero_add_pi_path

/--
[circleIntegral_comp_sq_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture8.lean)
-/
@[path]
private lemma circleIntegral_comp_sq_eq_zero_path
  {f : ℂ → ℂ}
  {R : ℝ} :
-- imply
  (∮ z in C(0, R), f (z ^ 2)) = 0 := by
-- proof
  simp only [circleIntegral]
  set g : ℝ → ℂ := fun θ => deriv (circleMap 0 R) θ • f ((circleMap 0 R θ) ^ 2)
  have hanti : ∀ θ, g (θ + π) = -g θ := by
    intro θ
    show deriv (circleMap 0 R) (θ + π) • f ((circleMap 0 R (θ + π)) ^ 2) =
      -(deriv (circleMap 0 R) θ • f ((circleMap 0 R θ) ^ 2))
    rw [deriv_circleMap, deriv_circleMap, circleMap_zero_add_pi_path]
    simp only [smul_eq_mul, neg_pow_two]
    ring
  have h2pi : (2 : ℝ) * π = π + π := by ring
  rw [h2pi]
  by_cases hint : IntervalIntegrable g volume 0 (π + π)
  ·
    have hpi_pos : (0 : ℝ) ≤ π := le_of_lt pi_pos
    have hint1 : IntervalIntegrable g volume 0 π := by
      apply hint.mono_set
      rw [uIcc_of_le hpi_pos, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right (by linarith)
    have hint2 : IntervalIntegrable g volume π (π + π) := by
      apply hint.mono_set
      rw [uIcc_of_le (by linarith : π ≤ π + π), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left hpi_pos
    rw [← integral_add_adjacent_intervals hint1 hint2]
    have hsub : ∫ x in π..(π + π), g x = ∫ x in (0 : ℝ)..π, g (x + π) := by
      rw [integral_comp_add_right]
      simp only [zero_add]
    rw [hsub]
    have hcongr : (∫ θ in (0 : ℝ)..π, g (θ + π)) = -(∫ θ in (0 : ℝ)..π, g θ) := by
      rw [show (fun θ => g (θ + π)) = fun θ => -g θ from funext (fun θ => hanti θ)]
      exact intervalIntegral.integral_neg
    rw [hcongr]
    simp
  ·
    exact integral_undef hint


-- created on 2026-10-23
-- updated on 2026-12-30