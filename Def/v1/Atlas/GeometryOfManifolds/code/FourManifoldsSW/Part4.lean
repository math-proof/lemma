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
public import Def.v1.Atlas.GeometryOfManifolds.code.FourManifoldsSW.Part3
public import Structure.SWSolution.DiracOperatorSpinc.SectionsPlus.Ω2.Real.Le0SupNormSq.EqSupNormSqNormSqPlusSpinc.Real.Real.Real.Le0LaplacianTerm.Le0CovDerivNormSq.Real.Real.Real.EqConnLapInnerProdAddLaplacianTermCovDerivNormSq.Eq_TracelessQuadraticSpinc.EqCliffordInnerProdHermitianInnerPlus_ΓOn2formsSpinc.EqCliffordInnerProdMulDiv1_PowSupNormSq2.Real.Real.EqDiracSq_diagonal_eq_connLapConnLapInnerProd.EqDiracSq_offdiagonal_eq_curvatureAddMulSDiv.EqDiracSqInnerProdAddDiracSq_diagonal_eq_connLapDiracSq_offdiagonal_eq_curvature.EqDiracSqInnerProd0

@[expose] public section

open Manifold

set_option autoImplicit false


noncomputable section

/-- A Seiberg-Witten solution is *reducible* if its spinor vanishes identically: $\psi \equiv 0$. -/
def SWSolution.isReducible
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {Ω1 Ω2 : Type*} [AddCommGroup Ω1] [Module ℝ Ω1] [AddCommGroup Ω2] [Module ℝ Ω2]
    {spinc : SpinCStructure M Ω1 Ω2}
    (sol : SWSolution spinc) : Prop :=
  letI := spinc.instACGPlus
  sol.ψ = 0

end
