module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.SeparableClosure
public import Theorem.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part4
open groupCohomology


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GaloisCohomology.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace GaloisCohomology.ContCrossedHom

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace G] [TopologicalSpace A] [ContinuousAdd A] [ContinuousNeg A]

/-- Continuous crossed homomorphisms form an additive commutative group. -/
instance : AddCommGroup (ContCrossedHom G A) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  add_assoc α β γ := by ext g; simp [add_assoc]
  zero_add α := by ext g; simp
  add_zero α := by ext g; simp
  add_comm α β := by ext g; simp [add_comm]
  neg_add_cancel α := by ext g; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

end GaloisCohomology.ContCrossedHom
