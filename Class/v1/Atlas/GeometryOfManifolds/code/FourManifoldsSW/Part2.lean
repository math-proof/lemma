module


/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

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
public section

open Manifold

set_option autoImplicit false


noncomputable section

/-- Typeclass for a compact (simply connected) 4-manifold $M$. -/
class IsCompactSimplyConnected4Manifold
    (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] : Prop where
  compact : CompactSpace M

end
