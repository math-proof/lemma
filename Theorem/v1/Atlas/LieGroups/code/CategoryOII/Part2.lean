module
import all Def.v1.Atlas.LieGroups.code.CategoryOII.Part2
public import Def.v1.Atlas.LieGroups.code.CategoryO.Part3
public import Theorem.Int.IsInQPlus0
public import Lemma.Int.SurjectiveFun_Comp.Surjective
public import Def.v1.Atlas.LieGroups.code.TensorHomAxiom
public import Def.v1.Atlas.LieGroups.code.CategoryOII.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryOII.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open Classical

variable {R' : Type*} [CommRing R']
  {L' : Type*} [LieRing L'] [LieAlgebra R' L']
  {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R' M₁]
    [LieRingModule L' M₁] [LieModule R' L' M₁]
    [AddCommGroup M₂] [Module R' M₂]
    [LieRingModule L' M₂] [LieModule R' L' M₂]

variable {N' : Type*} [AddCommGroup N'] [Module R' N']
    [LieRingModule L' N'] [LieModule R' L' N']

omit [LieAlgebra R' L'] [LieModule R' L' M₁] [LieModule R' L' M₂] [LieModule R' L' N'] in
@[simp] lemma prodLieModuleHom_apply
    (f₁ : M₁ →ₗ⁅R', L'⁆ N') (f₂ : M₂ →ₗ⁅R', L'⁆ N') (m : M₁ × M₂) :
    prodLieModuleHom f₁ f₂ m = f₁ m.1 + f₂ m.2 := by
  unfold prodLieModuleHom
  rfl

end
