/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/GaussBonnet.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Def.v1.Atlas.DifferentialGeometry.code.GaussMapDegree.Part4
public import Lemma.Real.Atlas.v1.DifferentialGeometry.code.GaussMapDegree
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Hypersurfaces
public import Def.v1.Atlas.DifferentialGeometry.code.Hypersurfaces
public import Def.v1.Atlas.DifferentialGeometry.code.GaussBonnet.Part3
public import Structure.CombinatorialGaussBonnet.MovingFrameWithSingularities.FinsetEuclideanSpaceRealFin3.All_In.FunctionU21A5SDiff_SingularPointsEuclideanSpaceRealFin3.FunctionU21A5SDiff_SingularPointsEuclideanSpaceRealFin3.FunctionU21A5SDiff_SingularPointsEuclideanSpaceRealFin3.All_EqNormFrame₁_1.All_EqNormFrame₂_1.All_EqNormSurfaceNormal_1.All_EqInnerFrame₁_Frame₂_0.All_EqInnerFrame₁_SurfaceNormal_0.All_EqInnerFrame₂_SurfaceNormal_0.All_Lt0DetOfFun.Function_Int
public import Structure.CombinatorialGaussBonnet.CompactSurface.SetFunctionFin3Real.IsSmHypersurface2Carrier.IsCompactCarrier.Nonempty.FunctionFunctionSFin3Real.All_EqNormGaussMap_1.FunctionFunctionFin3_Real.FunctionFunctionSFin_Real.FunctionFunctionSFin_Real.All_EqGaussianCurvature_JacobianDetAtPointGaussMapLocalParamLocalParamInv_GaussMap.Int.EqIntegral_GaussianCurvature_DerivHausdorffMeasureMeasure2MulGaussMapDegreeMul4Pi.SurfaceTriangulation.FunctionVTriangulationFunctionFin3Real.All_InVertexPos_Carrier

@[expose] public section

open Finset Real


namespace CombinatorialGaussBonnet

attribute [instance] CompactCombinatorialSurface.finVertex

attribute [instance] CompactCombinatorialSurface.finEdge

attribute [instance] CompactCombinatorialSurface.decEdge

variable (S : CompactCombinatorialSurface)

attribute [instance] SurfaceTriangulation.finV

attribute [instance] SurfaceTriangulation.finE

attribute [instance] SurfaceTriangulation.finF

attribute [instance] SurfaceTriangulation.decV

attribute [instance] SurfaceTriangulation.decF

variable (T : SurfaceTriangulation)

attribute [instance] Triangulation.finVertex

attribute [instance] Triangulation.finEdge

attribute [instance] Triangulation.finFace

attribute [instance] Triangulation.decVertex

attribute [instance] Triangulation.decEdge

attribute [instance] Triangulation.decFace

variable {M : Set (Fin 3 → ℝ)} (τ : Triangulation M)

noncomputable def CompactSurface.eulerCharacteristic (M : CompactSurface) : ℤ :=
  M.triangulation.eulerCharacteristic

noncomputable def CompactSurface.totalGaussianCurvature (M : CompactSurface) : ℝ :=
  ∫ p in M.carrier, M.gaussianCurvature p ∂(MeasureTheory.Measure.hausdorffMeasure (2 : ℝ))

end CombinatorialGaussBonnet
