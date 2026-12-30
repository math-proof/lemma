/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/Lemma23_7.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.v1.Atlas.LieGroups.code.HarishChandraIsomorphism
@[expose] public section


universe u
variable {R : Type u} [CommRing R] [IsDomain R]
variable {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra R 𝔤]
variable {Δ : TriangularDecomposition R 𝔤}
structure SupportData_23_7
    (wg : WeylGroupData Δ) where
  support : Set ((Δ.𝔥 →ₗ[R] R) × (Δ.𝔥 →ₗ[R] R))
  weyl_equivariant : ∀ (w : wg.W) (p : (Δ.𝔥 →ₗ[R] R) × (Δ.𝔥 →ₗ[R] R)),
    p ∈ support → (wg.dualAction w p.1, wg.dualAction w p.2) ∈ support
