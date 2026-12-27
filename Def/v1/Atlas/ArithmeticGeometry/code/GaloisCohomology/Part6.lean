module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.SeparableClosure
public import Abbrev.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology
open groupCohomology


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GaloisCohomology.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace GaloisCohomology


/-- The canonical projection $\mathrm{ContCrossedHom}(G, A) \to H^1(G, A)$. -/
def H1.mk (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace G] [TopologicalSpace A] [ContinuousAdd A] [ContinuousNeg A]
    [ContinuousSMul G A] (α : ContCrossedHom G A) : H1 G A :=
  QuotientAddGroup.mk α

end GaloisCohomology
