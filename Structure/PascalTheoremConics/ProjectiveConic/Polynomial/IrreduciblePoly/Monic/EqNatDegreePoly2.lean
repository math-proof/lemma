/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PascalTheorem.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicGeometryI.code.PascalCurves.Part2
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.PascalCurves
public import Def.v1.Atlas.AlgebraicGeometryI.code.PascalTheorem
@[expose] public section
open Polynomial


namespace PascalTheoremConics

/-- A projective conic given by an irreducible monic polynomial of degree 2. -/
structure ProjectiveConic (k : Type*) [Field k] where
  poly : Polynomial k
  irred : Irreducible poly
  monic : poly.Monic
  deg : poly.natDegree = 2

end PascalTheoremConics
