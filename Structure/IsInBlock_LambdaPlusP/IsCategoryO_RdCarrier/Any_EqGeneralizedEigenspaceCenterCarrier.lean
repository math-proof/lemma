/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BernsteinGelfandEquivalence.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.LieGroups.code.BernsteinGelfandEquivalence
@[expose] public section
open TensorProduct


universe u_R u_g u_mod
variable {R : Type u_R} [CommRing R]
variable {g : Type u_g} [LieRing g] [LieAlgebra R g]
structure IsInBlock_LambdaPlusP
    {D : TriangularDecomposition R g}
    (rd : TriangularDecomposition.PositiveRootData D)
    (X : LieModuleObj.{u_R, u_g, u_mod} R g)
    (theta : CenterCharacter R g) : Prop where
  inCategoryO : IsCategoryO D rd X.carrier
  existsUEAAction :
    ∃ (ueaAct : UniversalEnvelopingAlgebra R g →ₐ[R] Module.End R X.carrier),
      GeneralizedEigenspaceCenter X.carrier ueaAct theta = ⊤
