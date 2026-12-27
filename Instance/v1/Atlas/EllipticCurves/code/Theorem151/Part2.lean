module
public import Def.v1.Atlas.EllipticCurves.code.WeierstrassP
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.WeierstrassP
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.Uniformization
public import Def.v1.Atlas.EllipticCurves.code.Uniformization
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Def.v1.Atlas.EllipticCurves.code.Theorem151.Part2
public import Abbrev.ComplexLattice.Type
open Complex


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Theorem151.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

namespace ComplexLattice

variable (L : ComplexLattice)

/-- The complex torus inherits the additive group structure from the quotient
of `ℂ` by `L`. -/
instance : AddCommGroup L.complexTorus :=
  QuotientAddGroup.Quotient.addCommGroup L.toAddSubgroup

end ComplexLattice
end
