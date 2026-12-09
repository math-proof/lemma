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
public import Theorem.Probability.LevyKhintchin.Part2

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal MeasureTheory Topology

/-!
# The Lévy–Khintchin representation

This file proves the one-dimensional Lévy–Khintchin characterization of infinitely divisible
probability measures, with the hard truncation convention at radius one.
-/


namespace MetaMathlibExt

noncomputable def lkPoissonCoeff (ρ : Measure ℝ) (n : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-ρ.real Set.univ) / (n.factorial : ℝ))

noncomputable def lkCompoundPoisson (ρ : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ lkPoissonCoeff ρ n • lkConvPow ρ n

end MetaMathlibExt

namespace MetaMathlibExt

public theorem lkPoissonCoeff_toReal (ρ : Measure ℝ) (n : ℕ) :
  (lkPoissonCoeff ρ n).toReal =
    Real.exp (-ρ.real Set.univ) / (n.factorial : ℝ) := by
  rw [lkPoissonCoeff, ENNReal.toReal_ofReal]
  positivity

public theorem lk_integrable_exp_mul_I (ρ : Measure ℝ) [IsFiniteMeasure ρ] (t : ℝ) :
  Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) ρ := by
  have h_cont : Continuous
    (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) := by fun_prop
  refine Integrable.of_bound h_cont.stronglyMeasurable.aestronglyMeasurable 1 ?_
  exact ae_of_all ρ fun x ↦ by
    rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    rw [Complex.norm_exp_ofReal_mul_I]

end MetaMathlibExt
