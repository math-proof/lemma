module
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.AdvancedKahler
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.ManifoldDFS
public import Def.v1.Atlas.GeometryOfManifolds.code.ManifoldDFS.Part2
public import Abbrev.v1.Atlas.GeometryOfManifolds.code.ComplexProjectiveSpace
set_option autoImplicit false
open scoped Manifold ContDiff


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ComplexProjectiveSpace.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

/-- The differential-form-space structure on $\mathbb{CP}^n$. -/
noncomputable instance instCPnDFS (n : ℕ) :
    DifferentialFormSpace (CPn_Ω n) (CPn_VF n) :=
  manifoldDFS (𝓡 (2 * n)) (ComplexProjectiveSpace n)


end
