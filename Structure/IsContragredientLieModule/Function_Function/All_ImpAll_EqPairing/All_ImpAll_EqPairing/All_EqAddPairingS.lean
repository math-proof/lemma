/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/TranslationFunctors.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Algebra.Lie.Basic
@[expose] public section


variable {R : Type*} [CommRing R]
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
structure IsContragredientLieModule
    (V : Type*) [AddCommGroup V] [Module R V]
    [LieRingModule 𝔤 V] [LieModule R 𝔤 V]
    (W : Type*) [AddCommGroup W] [Module R W]
    [LieRingModule 𝔤 W] [LieModule R 𝔤 W] where
  pairing : V →ₗ[R] W →ₗ[R] R
  nondegenerate_left : ∀ v : V, (∀ w : W, pairing v w = 0) → v = 0
  nondegenerate_right : ∀ w : W, (∀ v : V, pairing v w = 0) → w = 0
  equivariant : ∀ (x : 𝔤) (v : V) (w : W),
    pairing (⁅x, v⁆) w + pairing v (⁅x, w⁆) = 0
