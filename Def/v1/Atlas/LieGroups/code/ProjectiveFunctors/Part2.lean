module
public import Def.v1.Atlas.LieGroups.code.CategoryOII.Part3
public import Theorem.Int.WeightLE.of.BruhatLE
public import Theorem.Int.FGUeaIotaRange
public import Theorem.Int.IsCategoryOA.of.IsCategoryOB
public import Def.v1.Atlas.LieGroups.code.DufloJoseph.Part8
public import Structure.v1.Atlas.LieGroups.code.TensorO
public import Structure.v1.Atlas.LieGroups.code.ProjectiveFunctors.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/ProjectiveFunctors.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open scoped TensorProduct

universe u

namespace ProjectiveFunctors

variable {R : Type u} [CommRing R]

variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra R 𝔤]

attribute [instance] RepGfObj.inst_addCommGroup RepGfObj.inst_module
  RepGfObj.inst_lieRingModule RepGfObj.inst_lieModule

@[expose]
def RepGfHom.comp {M N P : RepGfObj R 𝔤} (g : RepGfHom N P) (f : RepGfHom M N) :
    RepGfHom M P where
  toFun := g.toFun.comp f.toFun

@[expose]
def RepGfHom.id (M : RepGfObj R 𝔤) : RepGfHom M M where
  toFun := LieModuleHom.id

@[expose]
def RepGfHom.EqAsMap {M N : RepGfObj R 𝔤} (f g : RepGfHom M N) : Prop :=
  ∀ x : M.carrier, f.toFun x = g.toFun x

opaque centerActsNilpotentlyShifted_of_order {R : Type u} [CommRing R]
    {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra R 𝔤]
    (Δ : TriangularDecomposition R 𝔤)
    (M : RepGfObj R 𝔤) (theta : Δ.𝔥 →ₗ[R] R) (n : ℕ) : Prop

@[expose]
def centerActsByScalar_prop {R : Type u} [CommRing R]
    {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra R 𝔤]
    (Δ : TriangularDecomposition R 𝔤)
    (M : RepGfObj R 𝔤) (theta : Δ.𝔥 →ₗ[R] R) : Prop :=
  centerActsNilpotentlyShifted_of_order Δ M theta 1

@[expose]
def centerActsNilpotentlyShifted_prop {R : Type u} [CommRing R]
    {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra R 𝔤]
    (Δ : TriangularDecomposition R 𝔤)
    (M : RepGfObj R 𝔤) (theta : Δ.𝔥 →ₗ[R] R) : Prop :=
  ∃ n, centerActsNilpotentlyShifted_of_order Δ M theta n

end ProjectiveFunctors
end
