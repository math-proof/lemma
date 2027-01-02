/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/DifferentialGeometry.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Def.v1.Atlas.DifferentialGeometry.code.ClosedCurves
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.ClosedCurves
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.DegreeTheory
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.ExteriorAlgebra
public import Lemma.Real.Atlas.v1.DifferentialGeometry.code.GaussBonnet
public import Lemma.Real.Atlas.v1.DifferentialGeometry.code.GaussMapDegree
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Geodesics
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Hypersurfaces
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Intrinsic
public import Lemma.Real.Atlas.v1.DifferentialGeometry.code.Manifolds
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Minkowski
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.NormalCurvature
public import Lemma.Real.Atlas.v1.DifferentialGeometry.code.PlaneCurves
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.SchwarzPick
public import Lemma.Real.Atlas.v1.DifferentialGeometry.code.SpaceCurves
public import Def.v1.Atlas.DifferentialGeometry.code.DegreeTheory
public import Def.v1.Atlas.DifferentialGeometry.code.ExteriorAlgebra.Part2
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.FourVertex
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Structure.v1.Atlas.DifferentialGeometry.code.FrameSingularity
public import Def.FrameSingularity.ProdRealS.ProdRealS
public import Def.FrameSingularity.Real.Real.FunctionProdSRealS
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Def.v1.Atlas.DifferentialGeometry.code.GaussBonnet.Part6
public import Structure.GaussBonnetBoundary.GeodesicTriangleRegion.DiscRegion.EqNumCornersToDiscRegion3.Real.Real.Real.EqTotalGeodesicCurvatureToDiscRegion0.EqExteriorAnglesToDiscRegionCastSymmCorners_eq0SubPiAngle₁.EqExteriorAnglesToDiscRegionCastSymmCorners_eq1SubPiAngle₂.EqExteriorAnglesToDiscRegionCastSymmCorners_eq2SubPiAngle₃
public import Abbrev.v1.Atlas.DifferentialGeometry.code.GaussMap
public import Def.v1.Atlas.DifferentialGeometry.code.GaussMapDegree.Part4
public import Def.v1.Atlas.DifferentialGeometry.code.GeodesicCurvature
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Def.v1.Atlas.DifferentialGeometry.code.GeodesicTriangles
public import Structure.Geodesics.ComparisonTriangle.EuclideanSpaceRealFin2.EuclideanSpaceRealFin2.EuclideanSpaceRealFin2.EqDistS.EqDistS.EqDistS
public import Class.v1.Atlas.DifferentialGeometry.code.Geodesics
public import Def.v1.Atlas.DifferentialGeometry.code.Hypersurfaces
public import Def.v1.Atlas.DifferentialGeometry.code.Intrinsic.Part4
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Def.v1.Atlas.DifferentialGeometry.code.Manifolds.Part5
public import Structure.Hypersurface.IsTangentCurve.Eq.HasDerivAt.All_In
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Def.v1.Atlas.DifferentialGeometry.code.Minkowski.Part2
public import Structure.Minkowski.IsGaussNormal.EqMinkowskiInner.All_EqMinkowskiInner.GtDetOrientationMatrixF
public import Def.v1.Atlas.DifferentialGeometry.code.NormalCurvature
public import Def.v1.Atlas.DifferentialGeometry.code.PlaneCurves.Part4
public import Theorem.v1.Atlas.DifferentialGeometry.code.Reparametrization
public import Def.v1.Atlas.DifferentialGeometry.code.SchwarzPick
public import Def.v1.Atlas.DifferentialGeometry.code.SpaceCurves

public section
