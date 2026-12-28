/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GaloisCohomology.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.SeparableClosure
public import Instance.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part3
public import Structure.GaloisCohomology.ContCrossedHom.CrossedHom.ContinuousToFun

@[expose] public section

open groupCohomology


namespace GaloisCohomology.ContCrossedHom

variable {G A : Type*} [Mul G] [AddCommGroup A] [SMul G A]
    [TopologicalSpace G] [TopologicalSpace A]

/-- A `ContCrossedHom G A` can be coerced to a function $G \to A$. -/
instance : FunLike (ContCrossedHom G A) G A where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; simp only [mk.injEq]
    exact CrossedHom.ext (fun x => congrFun h x)

end GaloisCohomology.ContCrossedHom
