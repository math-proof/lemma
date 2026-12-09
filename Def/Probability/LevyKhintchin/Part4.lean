/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/LevyKhintchin.lean -/

/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Theorem.Probability.LevyKhintchin.Part3

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal MeasureTheory Topology

/-!
# The Lévy–Khintchin representation

This file proves the one-dimensional Lévy–Khintchin characterization of infinitely divisible
probability measures, with the hard truncation convention at radius one.
-/


namespace MetaMathlibExt

noncomputable def lkCompensation (ν : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ x, Set.indicator {y : ℝ | |y| ≤ 1} id x ∂lkTruncate ν k

public theorem lk_integral_compensation (ν : Measure ℝ) (k : ℕ) (t : ℝ) :
  (∫ x, Set.indicator {y : ℝ | |y| ≤ 1}
    (fun y ↦ Complex.I * (t : ℂ) * (y : ℂ)) x ∂lkTruncate ν k) =
    Complex.I * (t : ℂ) * (lkCompensation ν k : ℂ) := by
  have h_fun :
    (fun x : ℝ ↦ Set.indicator {y : ℝ | |y| ≤ 1}
      (fun y ↦ Complex.I * (t : ℂ) * (y : ℂ)) x) =
      fun x ↦ Complex.I * (t : ℂ) *
        ((Set.indicator {y : ℝ | |y| ≤ 1} (id : ℝ → ℝ) x : ℝ) : ℂ) := by
    funext x
    by_cases hx : |x| ≤ 1 <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [h_fun, integral_const_mul, integral_complex_ofReal]
  rfl

end MetaMathlibExt
