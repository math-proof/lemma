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

@[expose] public section

open Real Set MeasureTheory


noncomputable section

namespace CM8

/-- The Newtonian-potential convolution in $\mathbb{R}^3$: given $f : \mathbb{R}^3 \to \mathbb{R}$,
`phiConvolution f x` is $\int_{\mathbb{R}^3} \Phi(x - y) f(y) \, d^3 y$, where $\Phi$ is the
3D fundamental solution of the Laplacian. -/
def phiConvolution (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∫ y : Fin 3 → ℝ, Phi3 (x - y) * f y

/-- The Laplacian $\Delta f = \sum_{i=1}^{3} \partial_i^2 f$ on $\mathbb{R}^3$, specialised from
the general `laplacian` to dimension three. -/
def laplacian3 (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  laplacian f x

/-- The outward unit normal vector $\hat{N}(\sigma)$ to a domain $\Omega \subseteq \mathbb{R}^n$
at a boundary point $\sigma$. Declared opaque since the construction is not relevant here. -/
opaque outwardUnitNormal : {n : ℕ} → Set (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
/-- Leibniz/differentiation-under-the-integral for the Newtonian potential: if $f$ is smooth and
compactly supported, then $\Delta(\Phi * f)(x) = \int \Phi(x-y) \Delta f(y) \, d^3y$. -/
def normalDeriv {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (σ : Fin n → ℝ) : ℝ :=
  fderiv ℝ f σ (outwardUnitNormal Ω σ)

/-- The surface (Hausdorff) measure on $\partial\Omega$, declared opaque since its precise
construction is not used here. -/
opaque surfaceMeasure : {n : ℕ} → Set (Fin n → ℝ) → Measure (Fin n → ℝ)

/-- The surface integral $\int_{\partial\Omega} f(\sigma) \, d\sigma$ of $f$ over the boundary
of $\Omega$, with respect to the surface measure. -/
def surfaceIntegral {n : ℕ} (Ω : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ σ in frontier Ω, f σ ∂(surfaceMeasure Ω)

/-- The surface area $\omega_n$ of the unit sphere $S^{n-1} \subset \mathbb{R}^n$, given by
$\omega_n = 2 \pi^{n/2} / \Gamma(n/2)$ for $n \ge 1$. -/
def unitSphereArea (n : ℕ) : ℝ :=
  if n = 0 then 1 else 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

/-- The fundamental solution $\Phi(x)$ of $-\Delta$ in $\mathbb{R}^n$ (equation 1.0.3): for
$n = 2$ it is $\tfrac{1}{2\pi}\log|x|$, and for $n \ge 3$ it is $-1/(\omega_n |x|^{n-2})$. -/
def FundSolN {n : ℕ} [Fact (2 ≤ n)] (x : Fin n → ℝ) : ℝ :=
  if n = 2 then
    (1 / (2 * Real.pi)) * Real.log (euclidNorm x)
  else
    -1 / (unitSphereArea n * (euclidNorm x) ^ (n - 2))

/-- Green's second identity on a Lipschitz domain $\Omega \subset \mathbb{R}^n$: for
$u, v \in C^2(\bar\Omega)$,
$$\int_\Omega \bigl(v \Delta u - u \Delta v\bigr)\, dy
   = \int_{\partial\Omega} \bigl(v \, \nabla_{\hat N} u - u \, \nabla_{\hat N} v\bigr)\, d\sigma.$$
-/
def sphereIntegral {n : ℕ} (center : Fin n → ℝ) (r : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ σ in Metric.sphere center r, f σ ∂(surfaceMeasure (Metric.ball center r))

end CM8
end
