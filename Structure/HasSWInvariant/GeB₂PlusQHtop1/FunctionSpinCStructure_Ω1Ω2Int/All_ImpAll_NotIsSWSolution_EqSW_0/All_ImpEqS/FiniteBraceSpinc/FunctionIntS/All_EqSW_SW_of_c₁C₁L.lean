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
public import Structure.SWModuliSpace.GaugeActionDataSpinc.Type.FunctionSWSolutionSpincQuotientType.All_IsSWSolution.All_IffEqQuotientProjS_GaugeEquivGauge.Int.Nat.Int.LeNatAbsSignedCountNumPoints
@[expose] public section
open Manifold


/-- Axiomatic data for the Seiberg-Witten invariant $\mathrm{SW} : \mathrm{Spin}^c(M) \to \mathbb{Z}$
on a compact 4-manifold $M$ with $b_2^+ \geq 1$: $\mathrm{SW}$ vanishes when the moduli space is
empty, equals the signed count in the zero-dimensional case, has finite support, and depends only
on $c_1(L)$. -/
structure HasSWInvariant
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (Ω1 Ω2 : Type*) [AddCommGroup Ω1] [Module ℝ Ω1] [AddCommGroup Ω2] [Module ℝ Ω2]
    [htop : Has4ManifoldTopology M] where
  b₂_plus_pos : htop.Q.b₂_plus ≥ 1
  SW : SpinCStructure M Ω1 Ω2 → ℤ
  SW_empty : ∀ (spinc : SpinCStructure M Ω1 Ω2) [Zero spinc.SectionsMinus],
    (∀ (sol : SWSolution spinc), ¬ IsSWSolution sol) → SW spinc = 0
  SW_count_dim_zero : ∀ (spinc : SpinCStructure M Ω1 Ω2) [Zero spinc.SectionsMinus]
    (Mod : SWModuliSpace spinc), Mod.expectedDim = 0 → SW spinc = Mod.signedCount
  SW_finiteness : Set.Finite {spinc : SpinCStructure M Ω1 Ω2 | SW spinc ≠ 0}
  SW_of_c₁ : ℤ → ℤ
  SW_eq_SW_of_c₁ : ∀ (spinc : SpinCStructure M Ω1 Ω2), SW spinc = SW_of_c₁ spinc.c₁_L
