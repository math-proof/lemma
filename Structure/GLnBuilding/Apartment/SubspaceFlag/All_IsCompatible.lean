/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLn.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.RelClasses
public import Mathlib.Data.Matrix.Basic
public import Def.v1.Atlas.Buildings.code.SphericalBuilding.GLn.Part2
@[expose] public section


namespace GLnBuilding

variable (k : Type*) [Field k] (n : ℕ)
/-- An apartment associated to the frame $F$: a flag every member of which is compatible
with $F$. -/
structure Apartment (F : Frame k n) where
  flag : SubspaceFlag k n
  compatible : ∀ V ∈ flag.chain, F.IsCompatible k n V

end GLnBuilding
