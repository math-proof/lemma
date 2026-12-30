/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/GrothendieckGroupO.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.LieGroups.code.HarishChandraIsomorphism.Part3
@[expose] public section


universe u
variable {R : Type u} [CommRing R]
variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra R 𝔤]
structure GrothendieckGroupBlock
    (Δ : TriangularDecomposition R 𝔤)
    (wg : WeylGroupData Δ) where
  carrier : Type u
  instACG : AddCommGroup carrier
  instMod : @Module ℤ carrier _ instACG.toAddCommMonoid
  delta_w : wg.W → carrier
  basis_injective : Function.Injective delta_w
  basis_linearIndep :
    letI := instACG; letI := instMod
    ∀ (c : wg.W → ℤ),
      (Finset.univ.sum (fun w => (c w) • (delta_w w)) = (0 : carrier)) →
      ∀ w, c w = 0
