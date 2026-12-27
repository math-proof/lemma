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
@[expose] public section
open Finset Real


namespace CombinatorialGaussBonnet

variable (S : CompactCombinatorialSurface)
variable (T : SurfaceTriangulation)
variable {M : Set (Fin 3 → ℝ)} (τ : Triangulation M)
structure CompactSurface where
  carrier : Set (Fin 3 → ℝ)
  carrier_smooth : GaussMapDegree.IsSmHypersurface 2 carrier
  carrier_compact : IsCompact carrier
  carrier_nonempty : carrier.Nonempty
  gaussMap : (Fin 3 → ℝ) → (Fin 3 → ℝ)
  gaussMap_maps_to_sphere : ∀ p ∈ carrier, ‖gaussMap p‖ = 1
  gaussianCurvature : (Fin 3 → ℝ) → ℝ
  localParam : (Fin 2 → ℝ) → Fin 3 → ℝ
  localParamInv : (Fin 3 → ℝ) → Fin 2 → ℝ
  gaussianCurvature_eq : ∀ p ∈ carrier,
    gaussianCurvature p = GaussMapDegree.jacobianDetAtPoint gaussMap
      localParam (localParamInv p) (gaussMap p)
  gaussMapDegree : ℤ
  gaussMapDegree_eq :
    (∫ p in carrier, gaussianCurvature p ∂(MeasureTheory.Measure.hausdorffMeasure (2 : ℝ))) =
      (gaussMapDegree : ℝ) * (4 * Real.pi)
  triangulation : SurfaceTriangulation
  vertexPos : triangulation.V → (Fin 3 → ℝ)
  vertices_in_carrier : ∀ v, vertexPos v ∈ carrier

end CombinatorialGaussBonnet
