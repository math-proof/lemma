/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Circle
public import Def.v1.Atlas.GeometryOfManifolds.code.FourManifoldsSW.Part4
@[expose] public section
open Manifold


/-- The perturbed Seiberg-Witten equations $D_A \psi = 0$ and
$\gamma(F_A^+) = (\psi^*\otimes\psi)_0 + \gamma(\mu)$ with perturbation $\mu \in \Omega^{2,+}$. -/
structure IsSWSolutionWith
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {Ω1 Ω2 : Type*} [AddCommGroup Ω1] [Module ℝ Ω1] [AddCommGroup Ω2] [Module ℝ Ω2]
    {spinc : SpinCStructure M Ω1 Ω2}
    (sol : SWSolution spinc)
    (μ : Ω2) : Prop where
  dirac_eq : letI := spinc.instACGMinus; letI := spinc.instModMinus
    sol.dirac.D_plus sol.ψ = 0
  curvature_eq : ∀ (φ : spinc.SectionsPlus),
    letI := spinc.instACGPlus; letI := spinc.instModPlus
    spinc.γ_on_2forms sol.F_A_plus φ =
      spinc.tracelessQuadratic sol.ψ φ + spinc.γ_on_2forms μ φ
