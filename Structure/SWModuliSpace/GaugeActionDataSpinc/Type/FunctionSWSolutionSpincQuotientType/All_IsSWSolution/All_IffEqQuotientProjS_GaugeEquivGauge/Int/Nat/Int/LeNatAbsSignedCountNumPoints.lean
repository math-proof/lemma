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
public import Theorem.v1.Atlas.GeometryOfManifolds.code.FourManifoldsSW
@[expose] public section
open Manifold


/-- The Seiberg-Witten moduli space $\mathcal{M}(S, g, \mu) = \{(A,\psi)\}/\mathcal{G}$ together
with its expected dimension $d(S)$, total point count, and a well-defined signed count for the
zero-dimensional case (whose absolute value is bounded by the cardinality). -/
structure SWModuliSpace
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {Ω1 Ω2 : Type*} [AddCommGroup Ω1] [Module ℝ Ω1] [AddCommGroup Ω2] [Module ℝ Ω2]
    (spinc : SpinCStructure M Ω1 Ω2)
    [htop : Has4ManifoldTopology M]
    [Zero spinc.SectionsMinus] where
  gauge : GaugeActionData spinc
  quotientType : Type
  quotientProj : SWSolution spinc → quotientType
  sol_is_solution : ∀ (sol : SWSolution spinc), IsSWSolution sol
  proj_faithful : ∀ (sol₁ sol₂ : SWSolution spinc),
    quotientProj sol₁ = quotientProj sol₂ ↔ GaugeEquiv gauge sol₁ sol₂
  expectedDim : ℤ
  numPoints : ℕ
  signedCount : ℤ
  signedCount_bound : signedCount.natAbs ≤ numPoints
