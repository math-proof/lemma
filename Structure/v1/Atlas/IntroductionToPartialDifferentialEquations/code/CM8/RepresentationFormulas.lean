/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM8/RepresentationFormulas.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Basic
public import Def.v1.Atlas.IntroductionToPartialDifferentialEquations.code.CM8.GreenFunctions.Part2
public import Structure.CM8.IsGreenDecomposition.All_Eq_Sub.All_EqLaplacian.All_Eq
public import Theorem.Real.Atlas.v1.IntroductionToPartialDifferentialEquations.code.CM8.GreenFunctions
public import Def.v1.Atlas.IntroductionToPartialDifferentialEquations.code.CM8.RepresentationFormulas
open Real Set MeasureTheory


public noncomputable section

namespace CM8

/-- The deviation sphere integral $\int (u(\sigma) - u(x)) \nabla_{\hat N}\Phi(x-\sigma)$
tends to $0$ as $\varepsilon \downarrow 0$, obtained by combining the deviation bound with
the oscillation $\to 0$ result. -/
structure GreenFunctionN (n : ℕ) [Fact (2 ≤ n)] (Ω : Set (Fin n → ℝ)) where
  G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  corrector : (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  decomposition : ∀ x y, G x y = FundSolN (x - y) - corrector x y
  boundary_vanish : ∀ x ∈ Ω, ∀ σ ∈ frontier Ω, G x σ = 0
  corrector_harmonic : ∀ x ∈ Ω, ∀ y ∈ Ω, laplacian (corrector x) y = 0
  corrector_boundary : ∀ x ∈ Ω, ∀ σ ∈ frontier Ω, corrector x σ = FundSolN (x - σ)
  corrector_reg : ∀ x ∈ Ω, ContDiffOn ℝ 2 (corrector x) (closure Ω)

end CM8
end
