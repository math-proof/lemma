module

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/KahlerManifolds.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

public import Structure.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds.Part4
public import Class.HasH1Injectivity.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.CompactLagrangian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public section
set_option autoImplicit false

noncomputable section

open scoped Manifold

section DFSKahler

open DifferentialFormSpace

/-- A function $\varphi$ is strictly plurisubharmonic when the $(1,1)$-form $\partial\bar\partial\varphi$ is nondegenerate as a pairing on vector fields. -/
class IsStrictlyPlurisubharmonic
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (dol : DolbeaultOps (inst := inst)) (φ : Ω 0) : Prop where
  nondeg : Function.Injective (fun (X : VF) => inst.ι X (dol.del (dol.delbar φ)))

end DFSKahler
end
