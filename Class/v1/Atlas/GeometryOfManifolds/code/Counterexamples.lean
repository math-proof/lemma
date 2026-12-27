module

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Def.v1.Atlas.GeometryOfManifolds.code.Counterexamples.Part4
public section
set_option autoImplicit false

open DifferentialFormSpace

/-- Typeclass recording the rank of a free abelian group $G$. -/
class FreeAbelianRank (G : Type*) [CommGroup G] where
  rank : ℕ

