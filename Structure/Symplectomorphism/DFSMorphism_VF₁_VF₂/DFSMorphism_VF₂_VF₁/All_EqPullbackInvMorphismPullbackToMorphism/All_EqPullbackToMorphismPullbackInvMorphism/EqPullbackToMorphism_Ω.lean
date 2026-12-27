/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifolds.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
@[expose] public section
open DifferentialFormSpace


/-- A **symplectomorphism** (Definition 8): an invertible morphism of differential form spaces
$\varphi : (M_1, \omega_1) \to (M_2, \omega_2)$ satisfying $\varphi^* \omega_2 = \omega_1$. Encoded
with explicit two-sided inverse data at the level of pullbacks. -/
structure Symplectomorphism
    {Ω₁ : ℕ → Type*} {VF₁ : Type*}
    {Ω₂ : ℕ → Type*} {VF₂ : Type*}
    [inst₁ : DifferentialFormSpace Ω₁ VF₁] [inst₂ : DifferentialFormSpace Ω₂ VF₂]
    (S₁ : SymplecticManifold Ω₁ VF₁) (S₂ : SymplecticManifold Ω₂ VF₂) where
  toMorphism : DFSMorphism Ω₁ VF₁ Ω₂ VF₂
  invMorphism : DFSMorphism Ω₂ VF₂ Ω₁ VF₁
  left_inv : ∀ {p : ℕ} (β : Ω₂ p), invMorphism.pullback (toMorphism.pullback β) = β
  right_inv : ∀ {p : ℕ} (α : Ω₁ p), toMorphism.pullback (invMorphism.pullback α) = α
  pullback_symplectic : toMorphism.pullback S₂.ω = S₁.ω
