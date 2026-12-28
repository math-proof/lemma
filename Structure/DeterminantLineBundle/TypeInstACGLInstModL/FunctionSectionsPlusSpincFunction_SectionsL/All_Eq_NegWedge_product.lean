/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SpinCConnectionsAffine.lean -/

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
public import Def.v1.Atlas.GeometryOfManifolds.code.FourManifoldsSW
public import Class.AreHomeomorphic4Manifolds.Type.Type.TopologicalSpace.ChartedSpaceEuclideanSpaceRealFin4.TopologicalSpace.ChartedSpaceEuclideanSpaceRealFin4.Has4ManifoldTopology.Has4ManifoldTopology
public import Class.IsCompactSimplyConnected4Manifold.Type.TopologicalSpace.ChartedSpaceEuclideanSpaceRealFin4
public import Structure.SpinCStructure.Type.Type.AddCommGroupSectionsPlus.ModuleRealSectionsPlus.AddCommGroupSectionsMinus.ModuleRealSectionsMinus.NontrivialSectionsPlus.Int.FunctionIntS.FunctionIntS.FunctionΩ1Function_Real.FunctionΩ1FunctionSectionsPlusSectionsMinus.FunctionΩ1FunctionSectionsMinusSectionsPlus.FunctionΩ2FunctionSectionsPlusS.FunctionΩ2FunctionSectionsMinusS.FunctionΩ2S.All_EqHodge_starHodge_star.All_Eq.All_Eq_Neg.All_Eq_SMulMulNeg2Metric_pairing.FunctionSectionsPlusFunction_Real.FunctionSectionsPlusReal.All_Le0NormSqPlus.All_IffEqS_0.All_EqHermitianInnerPlus.All_Eq_Mul_HermitianInnerPlus
@[expose] public section


/-- Construction of the affine-space-over-$\Omega^1$ structure on spin-c connections, for an
arbitrary spin-c structure on $M$. -/
structure DeterminantLineBundle
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {Ω1 Ω2 : Type*} [AddCommGroup Ω1] [Module ℝ Ω1] [AddCommGroup Ω2] [Module ℝ Ω2]
    (spinc : SpinCStructure M Ω1 Ω2) where
  SectionsL : Type
  [instACGL : AddCommGroup SectionsL]
  [instModL : Module ℝ SectionsL]
  wedge_product : spinc.SectionsPlus → spinc.SectionsPlus → SectionsL
  wedge_antisymm : ∀ (ψ φ : spinc.SectionsPlus),
    wedge_product ψ φ = -wedge_product φ ψ
